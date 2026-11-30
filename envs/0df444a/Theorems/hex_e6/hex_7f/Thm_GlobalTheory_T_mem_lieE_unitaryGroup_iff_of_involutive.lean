-- Prove2me | Theorems.hex_e6.hex_7f.Thm_GlobalTheory_T_mem_lieE_unitaryGroup_iff_of_involutive
-- name    : GlobalTheory.T.mem_lieE_unitaryGroup_iff_of_involutive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:07:19.600961+00:00
-- url     : https://prove2.me/theorems/e67f5ecb-1264-51b9-b59e-e5a083feac51
-- title:
--   T: mem lie E unitary Group iff of involutive
-- statement:
--   The T construction uses the mem lie E unitary Group iff of involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemLieEUnitaryGroupIffOfInvolutiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemLieEUnitaryGroupIffOfInvolutiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutive
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_lieE_unitaryGroup_iff_of_involutive : ∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)), H * H = 1 → (x ∈ lieE (UH H) ↔ (unrealify x)ᴴ * H + H * unrealify x = 0) := by sorry
