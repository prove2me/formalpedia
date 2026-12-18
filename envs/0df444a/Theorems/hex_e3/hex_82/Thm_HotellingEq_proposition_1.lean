-- Prove2me | Theorems.hex_e3.hex_82.Thm_HotellingEq_proposition_1
-- name    : HotellingEq.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:20.576853+00:00
-- url     : https://prove2.me/theorems/e38295da-491a-5e08-9908-710c82ae04d4
-- title:
--   Proposition 1 — equilibria are locally optimal and globally stable
-- statement:
--   Let Pc ⊆ ℤ₊ be finite and the voters an arbitrary measure on [0, R]. A profile S = {s₁ < ⋯ < s_m} ⊆ Pc is a pure Nash equilibrium if and only if (i) each s_j is a best response in (s_{j−1}, s_{j+1}) ∩ Pc against s_{j−1} and s_{j+1}, and (ii) every candidate's utility is at least best-u(s_k, s_{k+1}) for every gap k ∈ {0, …, m} (with s₀ = −∞, s_{m+1} = +∞).
--
--   Differences from the source:
--   - encoding: voters: a measure F on [0, R]; F(a, b) is the voter mass of the closed interval [a, b] → VoterMeasure R: a finite Borel measure μ on ℝ with μ([0, R]ᶜ) = 0 and R > 0; F(a, b) = μ(Icc a b); reason: Lean convention for a voter distribution on [0, R]; same instances
--   - encoding: Pc ⊆ Z+ a finite set of candidate positions → Pc : Finset ℕ, cast to reals (PcR Pc); reason: Z+ read as the nonnegative integers; same instances
--   - encoding: strategy profile S = (s1, …, sm) of distinct positions, s1 < ⋯ < sm → a Finset ℝ of card m inside Pc (IsProfile); a candidate is identified with her position and s_{i−1}, s_{i+1} are leftNbr S s, rightNbr S s; reason: candidates are interchangeable and positions distinct; the utility depends only on the positions
--   - encoding: dummy candidates s0 = −∞, s_{m+1} = +∞ (B(±∞, Pv) = B2(±∞, Pv) = ∅) → ⊥ : WithBot ℝ and ⊤ : WithTop ℝ; on a dummy side the region is unbounded and no atom is split; reflection sets of a dummy are empty; reason: ℝ has no ±∞; same utilities
--   - encoding: max / best-u / best-r over (p, q) ∩ Pc → ∀-form bounds (BestUBound: every z ∈ (p, q) ∩ Pc gets at most v); reason: no value is assigned to an empty (p, q) ∩ Pc or an unattained maximum; equivalent wherever the maximum exists
-- source:
--   arXiv:2412.12523v2, Proposition 1, p. 6

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Proposition 1 (PDF p. 6): a profile `S ⊆ Pc` is an equilibrium iff (i) every candidate is a best response in the interval between her neighbours and (ii) the minimum utility is at least every `best-u` of a gap `(s_k, s_{k+1})`, `k ∈ {0, …, m}` (dummies `s₀ = −∞`, `s_{m+1} = +∞`); both in `∀`-form. -/
theorem proposition_1 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (S : Finset ℝ)
    (hS : (↑S : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ)) :
    IsPNE V.μ (↑(PcR Pc) : Set ℝ) S ↔
      ((∀ s ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr S s) (rightNbr S s) (utilSet V.μ S s)) ∧
        (∀ t ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) ⊥ S.min (utilSet V.μ S t) ∧
          ∀ s ∈ S, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (s : WithBot ℝ) (rightNbr S s) (utilSet V.μ S t))) := by sorry

end HotellingEq
