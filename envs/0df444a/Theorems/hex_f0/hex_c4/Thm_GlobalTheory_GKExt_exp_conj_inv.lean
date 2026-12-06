-- Prove2me | Theorems.hex_f0.hex_c4.Thm_GlobalTheory_GKExt_exp_conj_inv
-- name    : GlobalTheory.GKExt.exp_conj_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:39.802364+00:00
-- url     : https://prove2.me/theorems/f0c41d2b-bbbf-500c-b3d7-1a5a3edea993
-- title:
--   GKExt: exp conj inv
-- statement:
--   The GKExt construction uses the exp conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKModuleMapCuspFormsExtendsMultiplicitySpace.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKModuleMapCuspFormsExtendsMultiplicitySpace.lean#L47-L49

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMapStatement
import Definitions.hex_00.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlacePointCommuteOfNePlaceStatement
import Definitions.hex_80.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearGKMapExtendsToSmoothVectorsStatement
import Definitions.hex_b2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachMultMapEquivariantSobolevContinuStatement
import Definitions.hex_08.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicFormMultMapValueStatement
import Definitions.hex_cb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKMapExtensionLevelCharacterCovariantStatement
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKModuleMapCuspFormsExtendsMultiplicitySpace
import Theorems.hex_c6.hex_a4.Thm_GlobalTheory_SmVec_exp_conj_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GKExt

theorem GlobalTheory.GKExt.exp_conj_inv {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • (g⁻¹ * X * g)) = g⁻¹ * NormedSpace.exp (t • X) * g := by sorry
