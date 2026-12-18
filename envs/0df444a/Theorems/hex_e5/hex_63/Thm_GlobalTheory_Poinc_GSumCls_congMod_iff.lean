-- Prove2me | Theorems.hex_e5.hex_63.Thm_GlobalTheory_Poinc_GSumCls_congMod_iff
-- name    : GlobalTheory.Poinc.GSumCls.congMod_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:17:43.596951+00:00
-- url     : https://prove2.me/theorems/e56318b7-e1df-56e1-a84a-780fe35b8625
-- title:
--   GSum Cls: cong Mod iff
-- statement:
--   The GSum Cls construction uses the cong Mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperLevelValuesEqClassSumsPrescribedNorms.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperLevelValuesEqClassSumsPrescribedNorms.lean#L24-L31

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_9a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaWeightPartValueDependsTraitLabelsClassStatement
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartLeastVectorNormLeExpStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartUniqueLeastVectorAttainsExpStatement
import Definitions.hex_62.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNormsStatement
import Definitions.hex_d5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartsOverDividingThetaConstantIntegralStatement
import Definitions.hex_0d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsLift
import Definitions.hex_ea.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadNonnegOfInt
import Definitions.hex_1f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
import Definitions.hex_96.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperLevelValuesEqClassSumsPrescribedNorms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GSumCls

theorem GlobalTheory.Poinc.GSumCls.congMod_iff {X J : Type} [AddCommGroup X] (m : ℕ) (u v : J → X) :
    CongMod m u v ↔ ∀ i, CongMod m (u i) (v i) := by sorry
