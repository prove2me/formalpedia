-- Prove2me | Theorems.hex_f2.hex_57.Thm_UnitaryProducts_norm_sub_le_off_countable_of_contraction
-- name    : UnitaryProducts.norm_sub_le_off_countable_of_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:59.039054+00:00
-- url     : https://prove2.me/theorems/f2576ed3-487e-5030-9298-23e080fa3949
-- title:
--   Unitary Products: norm sub le off countable of contraction
-- statement:
--   **Duhamel against a Hermitian generator.**  If `U` is a contraction on `[a, b]` and `K'` is
--   Hermitian, continuous evolutions under `K` and `K'` whose generators stay within `η` of each other
--   drift apart by at most `η (b - a)`.  The equations and the bound are required only outside the
--   countable set `S`, and nothing is asked of `K` itself.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L284-L345
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L284-L345

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_le_off_countable_of_contraction {K K' U U' : ℝ → 𝕄} {a b η : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hK' : ∀ t ∈ Icc a b, t ∉ S → (K' t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hU'c : ContinuousOn U' (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hU' : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U' (-I • (K' t * U' t)) (Icc a b) t)
    (hUnit : ∀ t ∈ Icc a b, ‖U t‖ ≤ 1)
    (hη : ∀ t ∈ Icc a b, t ∉ S → ‖K t - K' t‖ ≤ η) :
    ‖U b - U' b‖ ≤ ‖U a - U' a‖ + η * (b - a) := by sorry
