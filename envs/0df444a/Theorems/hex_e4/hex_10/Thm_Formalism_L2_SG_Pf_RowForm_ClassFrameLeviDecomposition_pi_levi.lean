-- Prove2me | Theorems.hex_e4.hex_10.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameLeviDecomposition_pi_levi
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition.pi_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:16:43.044289+00:00
-- url     : https://prove2.me/theorems/e41088df-7d7c-5b69-a0f7-d434209b3f4f
-- title:
--   Class Frame Levi Decomposition: pi levi
-- statement:
--   The Class Frame Levi Decomposition construction uses the pi levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO3FrameValTrans.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO3FrameValTrans.lean#L15-L20

import Mathlib
import Definitions.hex_11.hex_0b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DecompPhaseCOf
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_a5.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO3FrameValTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameLeviDecomposition.pi_levi (w : D.what₂.Word) {n a h : X.B.I.Ginf} (hn : n ∈ X.NinfU w) (ha : a ∈ Formalism.L2.SG.RealObj.HsetU X w)
    (hh : h ∈ X.SinfU w) : X.piU w (a * h) = (X.piU w (n * a)).comp (X.piU w h) := by sorry
