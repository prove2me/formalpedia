-- Prove2me | Theorems.hex_f1.hex_6c.Thm_GlobalTheory_CCRFock_CommDM_sum_unitAt
-- name    : GlobalTheory.CCRFock.CommDM.sum_unitAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:03:35.034994+00:00
-- url     : https://prove2.me/theorems/f16c2d04-4fdc-5ce6-9a5e-e125ad726c63
-- title:
--   Comm DM: sum unit At
-- statement:
--   The Comm DM construction uses the sum unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergAnnihilationCreationCommutatorEqDelta.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergAnnihilationCreationCommutatorEqDelta.lean#L26-L44

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_62.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergAnnihilationCreationCommutatorEqDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.CCRFock GlobalTheory.CCRFock.CommDM
open GlobalTheory.CCRFock

theorem GlobalTheory.CCRFock.CommDM.sum_unitAt {W : Type} [Fintype W] [DecidableEq W] {P Q R S : ℕ} (j k : W × (Ix P Q × Ix R S)) (z z' : ℂ) :
    (∑ w, ∑ a, ∑ b, lineSign a b * unitAt j z w a b * star (unitAt k z' w a b)) =
      if j = k then lineSign j.2.1 j.2.2 * z * star z' else 0 := by sorry
