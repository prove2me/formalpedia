-- Prove2me | Theorems.hex_f3.hex_d4.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_add
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:42:17.746711+00:00
-- url     : https://prove2.me/theorems/f3d4a503-66d2-5e9a-bf31-5fd8653996cf
-- title:
--   Class Frame OO2 Aux: w Coord add
-- statement:
--   The Class Frame OO2 Aux construction uses the w Coord add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L104-L106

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

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_add {n k : ℕ} (ε : Fin n → Bool) (wb : Fin k → Fin n → ℂ) (y y' : Fin n → ℂ) :
    Formalism.L2.SG.RealObj.wCoord ε wb (y + y') = Formalism.L2.SG.RealObj.wCoord ε wb y + Formalism.L2.SG.RealObj.wCoord ε wb y' := by sorry
