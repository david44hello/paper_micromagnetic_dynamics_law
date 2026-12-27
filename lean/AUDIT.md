# Checking the declarations

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the exact names, modules, hypotheses beyond the model and comparison status. [PrintAxioms.lean](PrintAxioms.lean) prints the types and axiom sets of the main results. The verification command below checks the full map. Several entries describe different forms of the same mathematical statement.

From the Lean directory after building, run

```bash
python3 -B scripts/audit.py
```

The script imports the solution, prints the axiom dependencies of every mapped name and checks that no other axioms appear beyond `propext`, `Classical.choice` and `Quot.sound`. It also checks that the comparison list agrees with the map. Each body in the independent challenge is deliberately left open. The implementation is compiled separately.

The formal inputs include the solution equations, natural boundary conditions, regularity, end states and the existence of the limits specified in each statement. The [guide](WHAT_TO_READ.md) distinguishes them from the outside inputs used for the weighted levels and the general surface formula.

The numerical experiments and experimental records are outside this audit. The exact separation at the sample ellipsoid uses rational bounds on the defining integrals.
