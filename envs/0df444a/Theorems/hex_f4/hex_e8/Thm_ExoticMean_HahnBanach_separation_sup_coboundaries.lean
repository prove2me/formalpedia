-- Prove2me | Theorems.hex_f4.hex_e8.Thm_ExoticMean_HahnBanach_separation_sup_coboundaries
-- name    : ExoticMean.HahnBanach.separation_sup_coboundaries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:31.722372+00:00
-- url     : https://prove2.me/theorems/f4e83eef-a9a7-504b-a65f-621891d0f291
-- title:
--   Hahn Banach: separation sup coboundaries
-- statement:
--   The key estimate: adjoining all translation differences preserves the
--   norm separation of the constants.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L232-L253
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean#L232-L253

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

theorem ExoticMean.HahnBanach.separation_sup_coboundaries (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (hsep : ∀ c : ℝ, ∀ v ∈ V, |c| ≤ ‖c • e + v‖) :
    ∀ c : ℝ, ∀ w ∈ V ⊔ coboundaries R, |c| ≤ ‖c • e + w‖ := by sorry
