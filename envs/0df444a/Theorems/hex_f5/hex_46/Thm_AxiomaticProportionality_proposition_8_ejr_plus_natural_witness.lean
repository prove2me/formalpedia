-- Prove2me | Theorems.hex_f5.hex_46.Thm_AxiomaticProportionality_proposition_8_ejr_plus_natural_witness
-- name    : AxiomaticProportionality.proposition_8_ejr_plus_natural_witness
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:58.471237+00:00
-- url     : https://prove2.me/theorems/f5460dd8-8f73-58df-bd75-c2b4586a8e8c
-- title:
--   Proposition 8 — EJR+ with its natural witness is cohesiveness-based and individually discontent
-- statement:
--   EJR+ together with its natural witness function is cohesiveness-based and satisfies individual discontentment.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 8, printed p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

namespace AxiomaticProportionality

/-- **Proposition 8** (arXiv:2605.04612v1, printed p. 15, PDF p. 16). EJR+ together with its natural
witness function `w_EJR+` is cohesiveness-based and satisfies individual discontentment. -/
theorem proposition_8_ejr_plus_natural_witness :
    CohesivenessBased EJRPlus wEJRPlus ∧ IndividualDiscontentment EJRPlus wEJRPlus := by sorry

end AxiomaticProportionality
