-- Prove2me | Theorems.hex_e1.hex_31.Thm_GlobalTheory_LoopAct_stabU_mul
-- name    : GlobalTheory.LoopAct.stabU_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:20:32.872155+00:00
-- url     : https://prove2.me/theorems/e131d216-b18d-5241-8f5d-91258428d26b
-- title:
--   Loop Act: stab U mul
-- statement:
--   The Loop Act construction uses the stab U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabUMapEqOfRoots.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabUMapEqOfRoots.lean#L48-L54

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_6a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabUMapEqOfRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped Classical
open GlobalTheory GlobalTheory.LoopAct
variable {n m : ℕ}
variable {N : ℕ}

theorem GlobalTheory.LoopAct.stabU_mul {Z a b : Matrix (Fin N) (Fin N) ℂ} (hZ : IsUnit Z.det) (ha : a ∈ GlobalTheory.LoopV.stabU Z)
    (hb : b ∈ GlobalTheory.LoopV.stabU Z) : a * b ∈ GlobalTheory.LoopV.stabU Z := by sorry
