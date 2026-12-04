-- Prove2me | Theorems.hex_fd.hex_0d.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryMoves_xUn_move
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.xUn_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:44:01.474111+00:00
-- url     : https://prove2.me/theorems/fd0d0794-c8b4-5b73-80e4-30755af529f7
-- title:
--   Class Frame Unitary Moves: x Un move
-- statement:
--   The Class Frame Unitary Moves construction uses the x Un move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameMoveH.lean#L152-L167

import Mathlib
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_02.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameMoveH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves
variable {n r k : ℕ}
variable {ε : Fin n → Bool}

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryMoves.xUn_move (Z₂ Z Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (Ni Ai : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin (r + 1) → Fin n → ℂ) (hQ : ∀ b, Ni *ᵥ f b = ∑ c, Q c b • f c) (hA : ∀ b, Ai *ᵥ f b = f b)
    (hr : Pi.single (Fin.last r) 1 ᵥ* (adjugate Z₂ * Qᴴ) = Pi.single (Fin.last r) 1 ᵥ* adjugate Z) :
    Ai *ᵥ (Ni *ᵥ xUn Z₂ f) = xUn Z f := by sorry
