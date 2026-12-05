-- Prove2me | Theorems.hex_eb.hex_23.Thm_GlobalTheory_T_dilateLaw_pointKernel_of_coefficientKernel
-- name    : GlobalTheory.T.dilateLaw_pointKernel_of_coefficientKernel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:26:08.852159+00:00
-- url     : https://prove2.me/theorems/eb23b071-00e8-5dc8-ad57-f024993a7322
-- title:
--   T: dilate Law point Kernel of coefficient Kernel
-- statement:
--   The T construction uses the dilate Law point Kernel of coefficient Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DilateLawPointKernelOfCoefficientKernelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DilateLawPointKernelOfCoefficientKernelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernel
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dilateLaw_pointKernel_of_coefficientKernel : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T) (sp' : Split (B.J.A (i + 1)) B.J.T) (M : PtModel B.ch i) (M' : PtModel B.ch (i + 1)) (R : B.Real i sp M) (R' : B.Real (i + 1) sp' M') (k : B.Ker i) (K : KerPt M M'), K.TgtEq → Built.Dat.KerIs R R' K k → Built.Dat.KerDil k → K.DilLaw := by sorry
