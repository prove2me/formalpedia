-- Prove2me | Theorems.hex_e7.hex_8d.Thm_ExoticMean_Periodization_mean_support_bound
-- name    : ExoticMean.Periodization.mean_support_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:33.413581+00:00
-- url     : https://prove2.me/theorems/e78dabe1-2d3a-5f97-8937-6e2e9df1c729
-- title:
--   Periodization: mean support bound
-- statement:
--   The support bound `eq:J-bound`: if `|f| ≤ C` on `(a, b]` and `f = 0` elsewhere,
--   then `|J(f)| ≤ (b - a) C`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L380-L409
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L380-L409

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization

theorem ExoticMean.Periodization.mean_support_bound (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f)
    (f : TestFunction) (a b C : ℝ) (hab : a ≤ b) (_hC : 0 ≤ C)
    (hf : ∀ᵐ r ∂volume, ‖f.val r‖ ≤ (Ioc a b).indicator (fun _ => C) r) :
    ‖m (periodize f)‖ ≤ (b - a) * C := by sorry
