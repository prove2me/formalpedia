-- Prove2me | Theorems.hex_ec.hex_eb.Thm_ExoticMean_HahnBanach_exists_invariant_extension
-- name    : ExoticMean.HahnBanach.exists_invariant_extension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:35.059722+00:00
-- url     : https://prove2.me/theorems/ecebd52d-f050-5b96-bebf-671d7671eb71
-- title:
--   Hahn Banach: exists invariant extension
-- statement:
--   Translation-invariant Hahn–Banach extension: the main result of this file.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L327-L346
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L327-L346

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ExoticMean.HahnBanach.exists_invariant_extension (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (hsep : ∀ c : ℝ, ∀ v ∈ V, |c| ≤ ‖c • e + v‖) :
    ∃ m : E →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ m e = 1 ∧ (∀ v ∈ V, m v = 0) ∧
      ∀ a x, m (R.T a x) = m x := by sorry
