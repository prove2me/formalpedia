-- Prove2me | Theorems.hex_f7.hex_e8.Thm_AxiomaticProportionality_corollary_11_characterizes_ejr_plus
-- name    : AxiomaticProportionality.corollary_11_characterizes_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:18.450481+00:00
-- url     : https://prove2.me/theorems/f7e8cd45-d93c-549c-a285-ab8f0d5f4156
-- title:
--   Corollary 11 — characterization of EJR+ among witness-based notions
-- statement:
--   Let $f$ be a lower quota extension satisfying monotonicity and independence of approval swaps, and $w$ a witness function of $f$ such that $(f,w)$ is cohesiveness-based and satisfies individual discontentment. Then $f=\mathrm{EJR+}$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: LQ(I): |W ∩ C_x| ≥ min(⌊k n_x/n⌋, |C_x|) for every party C_x → for every voter i: min(k·|{j : A_j = A_i}| / n, |A_i|) ≤ |W ∩ A_i| (floor division in ℕ); reason: a party without voters imposes min(0, ·) = 0 and every party with voters is the ballot of each of its voters; LQ(I) is the same set on party-list instances
--   - encoding: witness function w(I, W) ⊆ 2^N ∖ {∅} for committees W; local embeddings by a bijection Φ_N : N′ → N̂′ and an injection Φ_C on W ∪ ⋃_{N′} A_i → WitnessFn defined on all Finset ℕ with (i), (ii) and ∅ ∉ w(I, W) imposed at committees; Φ_N, Φ_C total maps with Set.BijOn / Set.InjOn / Set.MapsTo on the relevant sets; reason: values at non-committees are never used; every partial map extends to a total one (voter types are non-empty, ℕ is infinite)
--   - encoding: (f, w) cohesiveness-based / satisfying individual discontentment / merge-proofness, for a witness function w of f → CohesivenessBased f w, IndividualDiscontentment f w and MergeProofness f w each include IsWitnessFunction f w; reason: Definitions 12–14 are stated for "a proportionality notion f with witness function w"
--   - encoding: f = EJR+ / f = PJR+ (equality of proportionality notions) → ∀ I, f I = EJRPlus I (resp. PJRPlus I); reason: equality of notions is equality of the selected sets on every instance
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Corollary 11, printed p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

namespace AxiomaticProportionality

/-- **Corollary 11** (arXiv:2605.04612v1, printed p. 16, PDF p. 17). Let `f` be a lower quota
extension satisfying monotonicity and independence of approval swaps, and `w` a witness function of
`f` such that `(f, w)` is cohesiveness-based and satisfies individual discontentment. Then
`f = EJR+`. -/
theorem corollary_11_characterizes_ejr_plus (f : ProportionalityNotion) (w : WitnessFn)
    (hf : LowerQuotaExtension f) (hm : Monotonicity f) (hs : IndependenceOfApprovalSwaps f)
    (hc : CohesivenessBased f w) (hd : IndividualDiscontentment f w) :
    ∀ I : Instance, f I = EJRPlus I := by sorry

end AxiomaticProportionality
