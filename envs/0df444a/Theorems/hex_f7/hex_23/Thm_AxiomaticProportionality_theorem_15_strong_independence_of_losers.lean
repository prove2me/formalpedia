-- Prove2me | Theorems.hex_f7.hex_23.Thm_AxiomaticProportionality_theorem_15_strong_independence_of_losers
-- name    : AxiomaticProportionality.theorem_15_strong_independence_of_losers
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:48.408581+00:00
-- url     : https://prove2.me/theorems/f7232a83-6067-57c9-bc2f-6d57c3461d96
-- title:
--   Theorem 15 — strong independence of losers and single-candidate justification (corrected: the clause W ∈ f(I|W) is added)
-- statement:
--   A proportionality notion $f$ satisfies strong independence of losers if and only if, for every instance $\mathcal I$ and committee $W$,
--   $$W\in f(\mathcal I)\iff W\in f(\mathcal I|_W)\text{ and }W\in f(\mathcal I|_{W\cup\{c\}})\text{ for every }c\in C\setminus W.$$
--   The printed condition omits the clause $W\in f(\mathcal I|_W)$. It still implies strong independence of losers, and this implication is also stated. The converse fails: the empty notion satisfies strong independence of losers but violates the printed condition on every instance with $C=W$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - reading: f(N, A, C′, k) and f(N, A, W ∪ {c}, k) in Definition 16 and Theorem 15 → f(I|C′) and f(I|W ∪ {c}) with C′, C″ ⊆ C; reason: a ballot must lie inside the candidate set; §2.1 defines the restricted instance I|C′ for exactly this
--   - correction: f satisfies strong independence of losers iff [W ∈ f(N, A, C, k) ⇔ there is no c ∈ C ∖ W with W ∉ f(N, A, W ∪ {c}, k)]; the "only if" direction is false: the empty notion satisfies strong independence of losers, but on any instance with C = W (m = k) the bracket demands W ∈ empt(I) → (StrongIndependenceOfLosers f ↔ SingleCandidateCondition f) ∧ (PrintedSingleCandidateCondition f → StrongIndependenceOfLosers f), where SingleCandidateCondition adds the clause W ∈ f(I|W) to the right-hand side; reason: the counterexample is proved in Solutions/verification/AxiomaticProportionality_sanity.lean (theorem_15_printed_only_if_false); the added clause is implied by the printed condition (apply it to I|W) and repairs exactly the case C = W, which the source proof (repeated unions over c ∈ C ∖ W) does not cover; the printed "if" direction is kept verbatim; excluded cases: none
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Theorem 15, printed p. 24 (PDF p. 25)

import Mathlib
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

namespace AxiomaticProportionality

/-- **Theorem 15** (arXiv:2605.04612v1, printed p. 24, PDF p. 25), **corrected**. A proportionality
notion `f` satisfies strong independence of losers if and only if, for every instance `I` and
committee `W`, `W ∈ f(I)` holds exactly when `W ∈ f(I|W)` and `W ∈ f(I|W ∪ {c})` for every
`c ∈ C ∖ W`. The printed condition (without the clause `W ∈ f(I|W)`) still implies strong
independence of losers, but is not implied by it: the empty notion satisfies strong independence of
losers and fails the printed condition on every instance with `C = W`. -/
theorem theorem_15_strong_independence_of_losers (f : ProportionalityNotion) :
    (StrongIndependenceOfLosers f ↔ SingleCandidateCondition f) ∧
      (PrintedSingleCandidateCondition f → StrongIndependenceOfLosers f) := by sorry

end AxiomaticProportionality
