-- Prove2me | Theorems.hex_db.hex_70.Thm_GlobalTheory_WeilRestrict_liftG_apply
-- name    : GlobalTheory.WeilRestrict.liftG_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:09:08.212014+00:00
-- url     : https://prove2.me/theorems/db7038ee-be6b-5fb1-bb01-b5112be091e6
-- title:
--   Weil Restrict: lift G apply
-- statement:
--   The Weil Restrict construction uses the lift G apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormVLeOfFix.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormVLeOfFix.lean#L20-L21

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.WeilRestrict
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]

theorem GlobalTheory.WeilRestrict.liftG_apply (τ : G K Ω) (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω x)
    (z : Ω) : liftG τ hτ z = τ z := by sorry

attribute [defeq] GlobalTheory.WeilRestrict.liftG_apply
