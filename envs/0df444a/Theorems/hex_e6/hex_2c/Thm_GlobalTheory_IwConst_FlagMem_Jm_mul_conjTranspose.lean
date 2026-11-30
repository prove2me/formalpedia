-- Prove2me | Theorems.hex_e6.hex_2c.Thm_GlobalTheory_IwConst_FlagMem_Jm_mul_conjTranspose
-- name    : GlobalTheory.IwConst.FlagMem.Jm_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:04:07.566352+00:00
-- url     : https://prove2.me/theorems/e62cd736-fde7-5852-8261-19c2ccd0e94e
-- title:
--   Flag Mem: Jm mul conj Transpose
-- statement:
--   The Flag Mem construction uses the Jm mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagRadicalLowersLeviKeeps.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagRadicalLowersLeviKeeps.lean#L21-L30

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeeps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.FlagMem
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.IwConst.FlagMem.Jm_mul_conjTranspose (m : Formalism.REAL.UJ ε) :
    Formalism.REAL.Jm ε * (uMat m)ᴴ = uMat m⁻¹ * Formalism.REAL.Jm ε := by sorry
