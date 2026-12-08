"""Central v2 configuration and policy constants for the formalization harness."""

from pathlib import Path

VALID_KINDS = {
    "definition",
    "conjecture",
    "external_hypothesis",
    "lemma",
    "proposition",
    "theorem",
    "corollary",
    "example",
}

PROVED_KINDS = {"lemma", "proposition", "theorem", "corollary", "example"}

VALID_TIERS = {"main", "core", "glue"}

VALID_STATUSES = {
    "pending",
    "stated",
    "audited",
    "frozen",
    "skeletonized",
    "proved",
    "verified",
    "stale",
}

PROVED_DEP_STATUSES = {"proved", "verified"}

FROZEN_RELATIVE_PATTERNS = [
    "Paper/Defs.lean",
    "Paper/ExternalHypotheses.lean",
    "Paper/Statements/**/*.lean",
]

ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

# Forbidden constructs in Proofs/ and Sanity/ (outside comments/strings).
FORBIDDEN_PROOF_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("bare_axiom", r"^\s*(?:private\s+|protected\s+)?axiom\b"),
    ("unsafe_decl", r"^\s*unsafe\b"),
    ("implemented_by", r"@\[[^\]]*\bimplemented_by\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("partial_def", r"^\s*(?:private\s+|protected\s+)?partial\b"),
    ("simple_graph_ban", r"\bSimpleGraph\b"),
]

# Forbidden constructs in Defs/, ExternalHypotheses.lean, and Statements/.
# Note: `SimpleGraph` is banned paper-wide because Q=(I,E) explicitly permits
# multiple parallel edges and self-loops (Section 1.1.2 & Section 2).
FORBIDDEN_STATEMENT_PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("bare_axiom", r"^\s*(?:private\s+|protected\s+)?axiom\b"),
    ("unsafe_decl", r"^\s*unsafe\b"),
    ("implemented_by", r"@\[[^\]]*\bimplemented_by\b"),
    ("simple_graph_ban", r"\bSimpleGraph\b"),
]


def default_root() -> Path:
    return Path(__file__).resolve().parent.parent
