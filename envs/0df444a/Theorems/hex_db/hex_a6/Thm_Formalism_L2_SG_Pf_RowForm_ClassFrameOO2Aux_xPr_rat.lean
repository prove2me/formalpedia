-- Prove2me | Theorems.hex_db.hex_a6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_xPr_rat
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.xPr_rat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:53:59.355599+00:00
-- url     : https://prove2.me/theorems/dba600c2-a7b0-511e-9c2d-dbe61fcdbff2
-- title:
--   Class Frame OO2 Aux: x Pr rat
-- statement:
--   The Class Frame OO2 Aux construction uses the x Pr rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L227-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L227-L233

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
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.xPr_rat (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    Formalism.L2.SG.RealObj.xPr ((ZE X u u' M).map (X.B.I.φ v)) (rl X v M) (Formalism.L2.SG.RealObj.frm X u' 1 v) =
      rv X.B.I v (xPrE X u u' M) := by sorry
