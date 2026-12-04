-- Prove2me | Theorems.hex_f6.hex_2b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_smul
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:42:46.644087+00:00
-- url     : https://prove2.me/theorems/f62bc9fd-1f39-5d4f-b8c4-a2ff794fb676
-- title:
--   Class Frame OO2 Aux: w Coord smul
-- statement:
--   The Class Frame OO2 Aux construction uses the w Coord smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L108-L110

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_smul {n k : ℕ} (ε : Fin n → Bool) (wb : Fin k → Fin n → ℂ) (c : ℂ) (y : Fin n → ℂ) :
    Formalism.L2.SG.RealObj.wCoord ε wb (c • y) = c • Formalism.L2.SG.RealObj.wCoord ε wb y := by sorry
