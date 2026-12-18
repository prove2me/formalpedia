-- Prove2me | Theorems.hex_f5.hex_bc.Thm_HotellingEq_lemma_2
-- name    : HotellingEq.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:31.649976+00:00
-- url     : https://prove2.me/theorems/f5bccf61-19b3-5f78-baff-e4a3ed7081d1
-- title:
--   Lemma 2 — shifts that cross no barrier preserve equilibrium
-- statement:
--   In a Section 3 equilibrium S: (right shift) if s_i ∉ A = B(s_{i−1}, Pv) ∪ B₂(s_{i−1}, Pv) ∪ B₂(s_{i−2}, Pv) ∪ Pv and x ∈ [0, R], s_i < x < s_{i+1}, A ∩ [s_i, x] = ∅, then S with s_i moved to x is an equilibrium; (left shift) the mirror statement with A = B(s_{i+1}, Pv) ∪ B₂(s_{i+1}, Pv) ∪ B₂(s_{i+2}, Pv) ∪ Pv and s_{i−1} < x < s_i, A ∩ [x, s_i] = ∅.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - reading: "let x be a location" → x ∈ [0, R]; reason: locations of Section 3 are points of Pc = [0, R]; needed when s_{i+1} = +∞
-- source:
--   arXiv:2412.12523v2, Lemma 2, p. 11

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Lemma 2 (PDF p. 11): in a PNE, shifting candidate `i` right (resp. left) to `x` between its neighbours without meeting `B(s_{i−1}) ∪ B₂(s_{i−1}) ∪ B₂(s_{i−2}) ∪ Pv` (resp. `B(s_{i+1}) ∪ B₂(s_{i+1}) ∪ B₂(s_{i+2}) ∪ Pv`) gives a PNE. -/
theorem lemma_2 (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) :
    (∀ s ∈ S, s ∉ barrierRight I.Pv S s → ∀ x ∈ I.Pc, s < x → (x : WithTop ℝ) < rightNbr S s →
        Disjoint (barrierRight I.Pv S s) (Set.Icc s x) → IsPNE I.μ I.Pc (moveTo S s x)) ∧
      (∀ s ∈ S, s ∉ barrierLeft I.Pv S s → ∀ x ∈ I.Pc, leftNbr S s < (x : WithBot ℝ) → x < s →
        Disjoint (barrierLeft I.Pv S s) (Set.Icc x s) → IsPNE I.μ I.Pc (moveTo S s x)) := by sorry

end HotellingEq
