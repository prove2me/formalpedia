-- Prove2me | Theorems.hex_f6.hex_83.Thm_Nikodym_LowerBound_hilbert_le_degree_mul_choose_of_eventually_bounds
-- name    : Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_eventually_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:30:40.998952+00:00
-- url     : https://prove2.me/theorems/f6839abc-a204-57ca-89bc-47613fa53b95
-- title:
--   Lower Bound: hilbert le degree mul choose of eventually bounds
-- statement:
--   Blueprint A04′/A08: under the eventual lower bound and the upper bound at every `t`, with
--   `0 < Δ`, the Hilbert function satisfies `hilbert I t ≤ degree I * (t + quotDim I).choose
--   (quotDim I)` for all `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L184-L189
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Degree.lean#L184-L189

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}

theorem Nikodym.LowerBound.hilbert_le_degree_mul_choose_of_eventually_bounds (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) (t : ℕ) :
    hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I) := by sorry
