-- Prove2me | Theorems.hex_fe.hex_3e.Thm_HotellingEq_proposition_4
-- name    : HotellingEq.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:52.359677+00:00
-- url     : https://prove2.me/theorems/fe3ed4e2-d74e-5718-872a-19b15f029904
-- title:
--   Proposition 4 — characterization of ϵ-equilibria
-- statement:
--   For ϵ ≥ 0, a profile S ⊆ Pc is an ϵ-equilibrium (no candidate gains more than ϵ by moving to Pc \ S) iff (i) u(s_j, S) ≥ best-u(s_{j−1}, s_{j+1}) − ϵ for all j and (ii) every candidate's utility is at least best-u(s_k, s_{k+1}) − ϵ for every gap k ∈ {0, …, m}.
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: max / best-u / best-r over (p, q) ∩ Pc → ∀-form bounds (BestUBound: every z ∈ (p, q) ∩ Pc gets at most v); reason: no value is assigned to an empty (p, q) ∩ Pc or an unattained maximum; equivalent wherever the maximum exists
--   - reading: ϵ-equilibrium (PDF 5): deviations s′i ∈ [0, 1] with |s′i − sj| ≥ δ → deviations to Pc \ S (IsEpsEq with δ = 0); reason: in Section 2 Pc is finite; [0, 1] is a leftover of a normalized interval (Definition 1 with slack ϵ)
-- source:
--   arXiv:2412.12523v2, Proposition 4, p. 19

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 4 (PDF p. 19): `S` is an `ϵ`-equilibrium (deviations to `Pc \ S`) iff (i) `u(s_j, S) ≥ best-u(s_{j−1}, s_{j+1}) − ϵ` for all `j` and (ii) `min_j u(s_j, S) ≥ max_k best-u(s_k, s_{k+1}) − ϵ`; `∀`-forms. -/
theorem proposition_4 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ)) :
    IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S ↔
      ((∀ s ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr S s) (rightNbr S s) (utilSet V.μ S s + ε)) ∧
        (∀ t ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) ⊥ S.min (utilSet V.μ S t + ε) ∧
          ∀ s ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (s : WithBot ℝ) (rightNbr S s) (utilSet V.μ S t + ε))) := by sorry

end HotellingEq
