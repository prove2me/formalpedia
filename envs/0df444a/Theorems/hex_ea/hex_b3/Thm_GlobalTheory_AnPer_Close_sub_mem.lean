-- Prove2me | Theorems.hex_ea.hex_b3.Thm_GlobalTheory_AnPer_Close_sub_mem
-- name    : GlobalTheory.AnPer.Close.sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:48:03.560358+00:00
-- url     : https://prove2.me/theorems/eab36f0d-7e59-50e7-8c42-ad95bd86062f
-- title:
--   Close: sub mem
-- statement:
--   The Close construction uses the sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EllFamNontrivial.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EllFamNontrivial.lean#L104-L114

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.AnPer.Close.sub_mem {W : Opens (Tot I g)} {C : Type} [CommRing C] {J : Ideal C} {ρ₁ ρ₂ : Hol W →+* C}
    (h : Close J ρ₁ ρ₂) (f : Hol W) : ρ₂ f - ρ₁ f ∈ J := by sorry
