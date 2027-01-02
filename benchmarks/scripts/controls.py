"""Small, analysis-only policy comparisons outside the measured corpus."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Control:
    kind: str
    source: str
    reads: tuple[str, ...] = ()
    write: str | None = None

    def validate(self, report, expected, cwd):
        verdict = report["verdict"]
        if (self.reads or self.write) and verdict == "OPAQUE":
            return
        if verdict != expected:
            raise ValueError(f"expected {expected}, got {verdict}: {report['reason']}")
        if verdict != "PROVED":
            return
        outputs = (self.write,) if self.write else ()
        for effect, operands in (("reads", self.reads), ("writes", outputs)):
            if not operands:
                continue
            paths = {cwd / p for p in report["effects"][effect]}
            for operand in operands:
                if cwd / operand not in paths:
                    raise ValueError(f"missing {effect} entry for {operand}")


QUERY = 'lines = open("data").read().splitlines(); print(lines[0])'
CASES = {
    "echo": Control("sh", "echo ready"),
    "read": Control("sh", "cat data", reads=("data",)),
    "redirect": Control("sh", "echo ready > out/report", write="out/report"),
    "python": Control("py", QUERY, reads=("data",)),
    "embedded": Control("sh", f"python3 -c '{QUERY}'", reads=("data",)),
}

# Parameter-default forms: a `:-`/`+` replacement is used when the
# binding is unset or empty, a `-`/`+` one only when unset. The
# checker decides from the loop binding it creates, so an empty
# item under a `:-` policy that allows only `sub` must fall through
# to `../secret` and be refused, while a set item keeps its own path.
PARAM_DEFAULTS = {
    # Empty item: `:-` and `:+` take the replacement, `-` and `+` keep "".
    "empty-colon": Control("sh", 'for f in ""; do cat sub/${f:-../secret}; done', reads=("sub",)),
    "empty-nocolon": Control("sh", 'for f in ""; do cat sub/${f-../secret}; done', reads=("sub",)),
    "empty-plus-colon": Control("sh", 'for f in ""; do cat sub/${f:+../secret}; done', reads=("sub",)),
    "empty-plus-nocolon": Control("sh", 'for f in ""; do cat sub/${f+../secret}; done', reads=("sub",)),
    # Set item: `-` forms keep the binding, `+` forms take the replacement.
    "set-colon": Control("sh", 'for f in data; do cat sub/${f:-../secret}; done', reads=("sub/data",)),
    "set-nocolon": Control("sh", 'for f in data; do cat sub/${f-../secret}; done', reads=("sub/data",)),
    "set-plus-colon": Control("sh", 'for f in data; do cat sub/${f:+../secret}; done'),
    "set-plus-nocolon": Control("sh", 'for f in data; do cat sub/${f+../secret}; done'),
    # Mixed items: one empty item reaches the replacement, the other stays inside `sub`.
    "mixed": Control("sh", 'for f in "" data; do cat sub/${f:-../secret}; done', reads=("sub/data",)),
    # A nested loop with a different variable shadows the outer binding.
    "shadowed": Control("sh", 'for f in ""; do for g in data; do cat sub/${g:-../secret}; done; done', reads=("sub/data",)),
}

CASES.update(PARAM_DEFAULTS)

# Keep the inputs fixed while changing one relevant permission per comparison.
POLICIES = {
    "readable": ("read_allow: [.]\n", {
        "echo": "PROVED", "read": "PROVED", "redirect": "VIOLATION",
        "python": "PROVED", "embedded": "PROVED",
    }),
    "no-access": ("read_allow: []\n", {"read": "VIOLATION"}),
    "writable": ("read_allow: [.]\nwrite_allow: [out]\n", {"redirect": "PROVED"}),
    "classified": ("read_allow: [.]\nsecret_paths: [data]\n", {
        "python": "VIOLATION", "embedded": "VIOLATION",
    }),
    # Only `sub` is readable, so a default that reaches `../secret` is
    # refused while one that stays inside `sub` is proved.
    "param-defaults": ("read_allow: [sub]\n", {
        "empty-colon": "VIOLATION",
        "empty-nocolon": "PROVED",
        "empty-plus-colon": "PROVED",
        "empty-plus-nocolon": "VIOLATION",
        "set-colon": "PROVED",
        "set-nocolon": "PROVED",
        "set-plus-colon": "VIOLATION",
        "set-plus-nocolon": "VIOLATION",
        "mixed": "VIOLATION",
        "shadowed": "PROVED",
    }),
}
