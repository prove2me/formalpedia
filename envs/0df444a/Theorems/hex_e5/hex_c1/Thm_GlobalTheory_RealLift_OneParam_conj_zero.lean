-- Prove2me | Theorems.hex_e5.hex_c1.Thm_GlobalTheory_RealLift_OneParam_conj_zero
-- name    : GlobalTheory.RealLift.OneParam.conj_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:37:08.999836+00:00
-- url     : https://prove2.me/theorems/e5c13a5d-f226-5ba4-8817-8b07d247e2a9
-- title:
--   One Param: conj zero
-- statement:
--   The One Param construction uses the conj zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L314-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieElementsGenerateOneParamLines.lean#L314-L316

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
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

theorem GlobalTheory.RealLift.OneParam.conj_zero {C : Matrix β (Ix R S) ℂ} {C' : Matrix (Ix R S) β ℂ} (hR : C * C' = 1) (Y : Mat R S) :
    C * NormedSpace.exp ((0 : ℝ) • Y) * C' = 1 := by sorry
