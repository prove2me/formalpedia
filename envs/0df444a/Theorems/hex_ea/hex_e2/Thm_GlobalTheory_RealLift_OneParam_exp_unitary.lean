-- Prove2me | Theorems.hex_ea.hex_e2.Thm_GlobalTheory_RealLift_OneParam_exp_unitary
-- name    : GlobalTheory.RealLift.OneParam.exp_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:47:22.961151+00:00
-- url     : https://prove2.me/theorems/eae21bb1-31f2-5a5f-be8d-38720429c5c5
-- title:
--   One Param: exp unitary
-- statement:
--   The One Param construction uses the exp unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L271-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L271-L295

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_4a.hex_99.Thm_GlobalTheory_SmoothForms_Bracket_exp_unitary
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
import Theorems.hex_25.hex_59.Thm_GlobalTheory_SmoothForms_SecondKind_exp_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.OneParam
open scoped Matrix
variable {β : Type} [Fintype β] [DecidableEq β] {R S : ℕ}

theorem GlobalTheory.RealLift.OneParam.exp_unitary {Y : Mat R S} (hY : Y ∈ upq R S) (t : ℝ) :
    (NormedSpace.exp (t • Y))ᵀ * Jm R S * (NormedSpace.exp (t • Y)).map star = Jm R S := by sorry
