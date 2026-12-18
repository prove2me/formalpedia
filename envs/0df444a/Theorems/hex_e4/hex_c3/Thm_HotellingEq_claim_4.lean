-- Prove2me | Theorems.hex_e4.hex_c3.Thm_HotellingEq_claim_4
-- name    : HotellingEq.claim_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:23.364401+00:00
-- url     : https://prove2.me/theorems/e4c38de8-d54f-5c9a-974d-2aa315770e61
-- title:
--   Claim 4 (proof of Lemma 2) — the set Z is nonempty
-- statement:
--   In Case I of the proof of Lemma 2 (S a Section 3 equilibrium, s_i outside A = B(s_{i−1}) ∪ B₂(s_{i−1}) ∪ B₂(s_{i−2}) ∪ Pv, x ∈ (s_i, s_{i+1}) ∩ [0, R] with A ∩ [s_i, x] = ∅, S′ = S with s_i moved to x, and a candidate k ∉ {i − 1, i} with a better deviation y ∈ (s_{i−1}, x) in S′), the set Z = {q ∈ B(s_i, Pv) | y ≤ q ≤ y + λ}, λ = x − s_i, is nonempty.
--
--   Differences from the source:
--   - encoding: a statement inside a proof → the proof's context as explicit hypotheses; reason: the claim is only meaningful in that context
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
-- source:
--   arXiv:2412.12523v2, Claim 4 (proof of Lemma 2), p. 24

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 4 (proof of Lemma 2, Case I, PDF p. 24): in the context of Case I (candidate `k ∉ {i − 1, i}` has a better deviation `y ∈ (s_{i−1}, x)` in `S′`), the set `Z = {q ∈ B(s_i, Pv) | y ≤ q ≤ y + λ}`, `λ = x − s_i`, is nonempty. -/
theorem claim_4 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (hsA : s ∉ barrierRight I.Pv S s) (x : ℝ)
    (hx : x ∈ I.Pc) (hsx : s < x) (hxr : (x : WithTop ℝ) < rightNbr S s)
    (hA : Disjoint (barrierRight I.Pv S s) (Set.Icc s x))
    (k : ℝ) (hk : k ∈ S) (hks : k ≠ s)
    (hkl : (k : WithBot ℝ) ≠ leftNbr S s) (y : ℝ) (hy : y ∈ I.Pc)
    (hyl : leftNbr S s < (y : WithBot ℝ)) (hyx : y < x) (hyS : y ∉ moveTo S s x)
    (hdev : utilSet I.μ (moveTo S s x) k < utilSet I.μ (insert y ((moveTo S s x).erase k)) y) :
    ({q : ℝ | q ∈ reflSet I.Pv s ∧ y ≤ q ∧ q ≤ y + (x - s)}).Nonempty := by sorry

end HotellingEq
