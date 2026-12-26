# DirectProofThreeValue

This is a lean project for proving the consistency and completeness of the propositional logic system Direct Proof under a Three Valued logic. As the proof of completeness is constructive, it will eventually be able to generate the proofs.

## Plan

- Define formulas
- Define sequents
- Define semantics
- Define deduction rules
- Define equivalence rules
- Define provability (existence only)
- Prove that provability implies semantic deduction
- Define provable equivalence (proof that only uses equivalence rules)
- Define DNF (Disjunctive Normal Form) with some notion of standard form (atoms in clauses are ordered sets with particular associativity, clauses in formula are an ordered set with particular associativity)
- Show that DNF Standard Form is unique up to semantic equivalence
- Show that every formula has a provably equivalent DNF
- Show that every DNF has a provably equivalent DNF Standard Form
- Show that if one standard form DNF semantically implies another, then one can prove the other
- Show that semantic deduction implies provability
- Define provability with sequential proof