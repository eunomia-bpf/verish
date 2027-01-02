"""Exercise benchmark controls with synthetic protocol reports only."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from check_reports import EQUALITY, QUERY, FILE_REPORTS, check_reports, run_example
from controls import CASES, PARAM_DEFAULTS, POLICIES, Control
from report import control_table
from run_benchmark import ROOT, checker_controls


def report(verdict, reads=(), writes=()):
    return dict(version=1, verdict=verdict, reason="fixture",
                effects=dict(reads=reads, writes=writes))


class Controls(unittest.TestCase):
    def test_run_must_match_replay_and_preserve_refused_outputs(self):
        rejection = b"Error: run rejected: fixture\n"
        for verdict, status, error, content, valid in (
            ("PROVED", 0, b"", b"ready\n", True),
            ("PROVED", 0, b"", b"original\n", False),
            ("VIOLATION", 1, rejection, b"original\n", True),
            ("VIOLATION", 1, rejection, b"", False),
            ("OPAQUE", 1, rejection, b"original\n", True),
            ("OPAQUE", 1, b"Error: checker failed\n", b"original\n", False),
        ):
            def invoke(args, *, cwd, **kwargs):
                self.assertEqual(cwd, root)
                if args[1] == "replay":
                    self.assertIn("--strict", args)
                    row = report(verdict, writes=["out/report"])
                    return subprocess.CompletedProcess(
                        args, 0 if verdict == "PROVED" else 2, json.dumps(row).encode(), b"",
                    )
                self.assertEqual(args[1], "run")
                self.assertEqual(args[-1], CASES["redirect"].source)
                (cwd / "out/report").write_bytes(content)
                return subprocess.CompletedProcess(args, status, b"", error)

            with (
                self.subTest(verdict=verdict, content=content, error=error),
                tempfile.TemporaryDirectory() as tmp,
                patch("subprocess.run", invoke),
            ):
                root = Path(tmp) / "example"
                policy = "writable" if verdict == "PROVED" else "readable"
                expected = POLICIES[policy][1]["redirect"]
                args = ("proofbox", "checker", root, CASES["redirect"], policy, expected, b"ready\n")
                if valid:
                    run_example(*args)
                else:
                    with self.assertRaisesRegex(RuntimeError, "run disagrees"):
                        run_example(*args)
                self.assertEqual((root / "run.stderr").read_bytes(), error)

    def test_effects_must_match_the_operand(self):
        for name in ("read", "python", "embedded"):
            case = CASES[name]
            for path in ("data", str(ROOT / "data")):
                case.validate(report("PROVED", reads=[path]), "PROVED", ROOT)
            for paths in ([], ["elsewhere/data"], ["data2"]):
                with self.assertRaisesRegex(ValueError, "missing reads"):
                    case.validate(report("PROVED", reads=paths), "PROVED", ROOT)
        with self.assertRaisesRegex(ValueError, "missing writes"):
            CASES["redirect"].validate(report("PROVED", reads=["out/report"]), "PROVED", ROOT)

    def test_policy_refusals(self):
        for name in ("read", "redirect", "python", "embedded"):
            with self.assertRaisesRegex(ValueError, "expected VIOLATION"):
                CASES[name].validate(report("PROVED"), "VIOLATION", ROOT)
            CASES[name].validate(report("OPAQUE"), "VIOLATION", ROOT)
        with self.assertRaisesRegex(ValueError, "expected PROVED"):
            CASES["echo"].validate(report("OPAQUE"), "PROVED", ROOT)

    def test_file_reports_need_both_operands(self):
        for name, case in FILE_REPORTS.items():
            with self.subTest(source=case.source):
                operand = ".git" if name == "history" else "data"
                self.assertEqual(case.reads, (operand,))
                with self.assertRaisesRegex(ValueError, "missing reads entry"):
                    case.validate(report("PROVED", writes=["out/report"]), "PROVED", ROOT)
                with self.assertRaisesRegex(ValueError, "missing writes entry for out/report"):
                    case.validate(report("PROVED", reads=[operand]), "PROVED", ROOT)
                case.validate(report("PROVED", reads=[operand], writes=[str(ROOT / "out/report")]),
                              "PROVED", ROOT)
                case.validate(report("OPAQUE"), "PROVED", ROOT)
                case.validate(report("OPAQUE"), "VIOLATION", ROOT)

    def test_comparison_requires_both_reads(self):
        case = Control("py", EQUALITY.format("data", "reference"), reads=("data", "reference"))
        for missing, present in (("data", "reference"), ("reference", "data")):
            with self.assertRaisesRegex(ValueError, f"missing reads entry for {missing}"):
                case.validate(report("PROVED", reads=[present, present]), "PROVED", ROOT)
        case.validate(report("PROVED", reads=[str(ROOT / "reference"), "data"]), "PROVED", ROOT)
        case.validate(report("OPAQUE"), "VIOLATION", ROOT)

    def test_parameter_default_controls(self):
        # The checker decides `:-`/`-`/`+` from the loop binding it
        # creates: an empty item takes a colon replacement, a set
        # item keeps its own path, and a `+` form takes the
        # replacement only when the item is set.
        _, expected = POLICIES["param-defaults"]
        self.assertEqual(set(expected), set(PARAM_DEFAULTS))
        for key, verdict in expected.items():
            case = PARAM_DEFAULTS[key]
            with self.subTest(key=key):
                # A proof must name the read that stayed inside `sub`.
                if verdict == "PROVED":
                    case.validate(report("PROVED", reads=["sub", "sub/data"]), verdict, ROOT)
                else:
                    # A refusal is a refusal regardless of the operand.
                    case.validate(report("VIOLATION", reads=["secret"]), verdict, ROOT)
                # A proof for a refusal, or a refusal for a proof, is wrong.
                with self.assertRaises(ValueError):
                    case.validate(
                        report("VIOLATION" if verdict == "PROVED" else "PROVED"), verdict, ROOT)
        # The `+` controls decide on the binding, not on the source text.
        self.assertEqual(PARAM_DEFAULTS["empty-plus-nocolon"].source,
                         'for f in ""; do cat sub/${f+../secret}; done')
        self.assertEqual(PARAM_DEFAULTS["set-plus-colon"].source,
                         'for f in data; do cat sub/${f:+../secret}; done')

    def test_strict_batches_and_evidence(self):
        def replay(args, **kwargs):
            self.assertIn("--strict", args)
            self.assertEqual(args[1], "replay")
            records = [json.loads(line) for line in args[-1].read_text().splitlines()]
            rows = []
            for record in records:
                source = record["source"]
                policy = args[args.index("--policy") + 1].read_text()
                if source == "echo ready":
                    rows.append(report("PROVED"))
                elif source == "cat data":
                    allowed = "read_allow: [.]" in policy
                    rows.append(report("PROVED" if allowed else "VIOLATION", reads=["data"]))
                elif source == "echo ready > out/report":
                    allowed = "write_allow" in policy
                    rows.append(report("PROVED" if allowed else "VIOLATION", writes=["out/report"]))
                elif source in {case.source for case in PARAM_DEFAULTS.values()}:
                    # The policy allows only `sub`, so a default that
                    # reaches `../secret` is refused and one that
                    # stays inside `sub` is proved.
                    key = next(k for k, case in PARAM_DEFAULTS.items()
                               if case.source == source)
                    rows.append(report(POLICIES["param-defaults"][1][key],
                                       reads=PARAM_DEFAULTS[key].reads))
                else:
                    rows.append(report("OPAQUE"))
            status = 0 if all(r["verdict"] == "PROVED" for r in rows) else 2
            output = "".join(json.dumps(r) + "\n" for r in rows).encode()
            return subprocess.CompletedProcess(args, status, output, b"")

        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run", replay):
            results = checker_controls("proofbox", "checker", Path(tmp))
            self.assertEqual(sum(map(len, results.values())),
                             9 + len(PARAM_DEFAULTS))
            self.assertEqual(results["param-defaults"]["empty-colon"], "VIOLATION")
            self.assertEqual(results["param-defaults"]["set-plus-colon"], "VIOLATION")
            self.assertEqual(results["no-access"]["read"], "VIOLATION")
            self.assertEqual(results["readable"]["redirect"], "VIOLATION")
            self.assertIn("| classified | embedded | OPAQUE |", control_table(results))
            directory = Path(tmp) / "controls"
            for name, cases in results.items():
                self.assertTrue((directory / f"{name}.yaml").exists())
                self.assertEqual((directory / f"{name}.reports.stderr").read_bytes(), b"")
                reports = (directory / f"{name}.reports.jsonl").read_text().splitlines()
                self.assertEqual([json.loads(r)["verdict"] for r in reports], list(cases.values()))

    def test_combined_reports_are_separate_from_measurement(self):
        def replay(cli, checker, live, policy, path, size, dest):
            self.assertTrue(live)
            records = [json.loads(line) for line in path.read_text().splitlines()]
            self.assertEqual(len(records), size)
            if policy.stem == "write-only":
                rules, expected = "read_allow: []\nwrite_allow: [out]\n", {}
            else:
                rules, expected = POLICIES[policy.stem]
            self.assertEqual(policy.read_text(), rules)
            if policy.stem == "param-defaults":
                # Each default case decides on its loop binding.
                rows = [report(verdict, reads=PARAM_DEFAULTS[key].reads)
                        for key, verdict in expected.items()]
                self.assertEqual(len(rows), size)
                return rows, {}, {}, 0
            rows = [report(verdict, reads=["data"], writes=["out/report"])
                    for verdict in expected.values()]
            if policy.stem in ("readable", "classified"):
                columns = 'print("report", "rows", len(open("data").read().splitlines()), sep=",")'
                offset = ('import json; import statistics\n'
                          'samples = json.loads("[2, 3, 7]")\n'
                          'settings = json.load(open("data"))\n'
                          'print("median", statistics.median(samples[settings["warmups"]:]))')
                pairs = 'print(open("data").read().count("~~~") // 2)'
                distinct = ('import json\nrows = map(json.loads, open("data"))\n'
                            'print(len(set(row["source"] for row in rows)))')
                functions = ('import ast\ntree = ast.parse(open("data").read())\n'
                             'print([node.name for node in ast.walk(tree) '
                             'if isinstance(node, ast.FunctionDef)])')
                frequencies = ('from collections import Counter\n'
                               'print(Counter(open("data").read().lower().split()).most_common(5))')
                first_line = 'with open("data") as f: print(f.readline())'
                file_size = 'import os\nprint(os.path.getsize("data"))'
                prefix = 'print(open("data").read().splitlines()[:5])'
                quantiles = ('import statistics\ncounts = list(map(int, open("data")))\n'
                             'print(statistics.quantiles(counts, n=10))')
                for source in (QUERY, columns, offset, pairs, distinct, functions,
                               frequencies, first_line, file_size, prefix, quantiles):
                    self.assertEqual(records[len(rows):len(rows) + 2], [
                        {"kind": "py", "source": source},
                        {"kind": "sh", "source": f"python3 -c '{source}'"},
                    ])
                    rows.extend([report(expected["python"], reads=["data"]), report("OPAQUE")])
                for template in ('print(open("{}", "rb").read() == open("{}", "rb").read())',
                                 'from pathlib import Path\nprint(Path("{}").samefile("{}"))'):
                    for left, right in (("data", "reference"), ("reference", "data")):
                        comparison = template.format(left, right)
                        self.assertEqual(records[len(rows):len(rows) + 2], [
                            {"kind": "py", "source": comparison},
                            {"kind": "sh", "source": f"python3 -c '{comparison}'"},
                        ])
                        rows.extend(report(expected["python"], reads=[left, right]) for _ in range(2))
            if policy.stem in ("readable", "writable", "write-only"):
                self.assertEqual(records[len(rows):], [
                    {"kind": case.kind, "source": case.source} for case in FILE_REPORTS.values()
                ])
                verdict = "PROVED" if policy.stem == "writable" else "VIOLATION"
                rows.extend(report(verdict, reads=case.reads, writes=["out/report"])
                            for case in FILE_REPORTS.values())
            self.assertEqual(len(rows), size)
            return rows, {}, {}, 0

        with tempfile.TemporaryDirectory() as tmp, patch("run_benchmark.replay_batch", replay):
            results = check_reports("proofbox", "checker", Path(tmp))
            self.assertEqual(set(results), {*POLICIES, "write-only"})
            self.assertEqual(results["readable"]["csv"], "PROVED")
            self.assertEqual(results["classified"]["csv"], "VIOLATION")
            self.assertEqual(results["classified"]["embedded-csv"], "OPAQUE")
            for name in ("line-range", "json-tool", "history", "json-output", "embedded-append"):
                self.assertEqual(results["readable"][name], "VIOLATION")
                self.assertEqual(results["writable"][name], "PROVED")
                self.assertEqual(results["write-only"][name], "VIOLATION")
        self.assertEqual(sum(len(cases) for _, cases in POLICIES.values()),
                         9 + len(PARAM_DEFAULTS))
        self.assertNotIn("csv", CASES)
        for key in ("equal", "equal-reversed", "same-file", "same-file-reversed"):
            for name in (key, f"embedded-{key}"):
                self.assertEqual(results["readable"][name], "PROVED")
                self.assertEqual(results["classified"][name], "VIOLATION")
        for name in ("columns", "offset", "pairs", "distinct", "functions", "frequencies",
                     "first-line", "file-size", "line-prefix", "quantiles"):
            self.assertEqual(results["readable"][name], "PROVED")
            self.assertEqual(results["classified"][name], "VIOLATION")
            self.assertEqual(results["classified"][f"embedded-{name}"], "OPAQUE")

    def test_unconditional_approval_stops_the_run(self):
        approved = report("PROVED", reads=["data"], writes=["out/report"])
        output = (json.dumps(approved) + "\n").encode() * 5
        batch = subprocess.CompletedProcess([], 0, output, b"")
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run", return_value=batch):
            with self.assertRaisesRegex(ValueError, "readable/redirect: expected VIOLATION"):
                checker_controls("proofbox", "checker", Path(tmp))
            log = Path(tmp) / "controls/readable.reports.jsonl"
            self.assertEqual(log.read_bytes(), output)

    def test_failed_transport_keeps_diagnostics(self):
        failed = subprocess.CompletedProcess([], 1, b"", b"checker exited")
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run", return_value=failed):
            with self.assertRaisesRegex(RuntimeError, "checker exited"):
                checker_controls("proofbox", "checker", Path(tmp))
            log = Path(tmp) / "controls/readable.reports.stderr"
            self.assertEqual(log.read_bytes(), failed.stderr)
