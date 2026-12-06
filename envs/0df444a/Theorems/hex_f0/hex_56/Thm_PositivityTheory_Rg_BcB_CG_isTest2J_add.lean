-- Prove2me | Theorems.hex_f0.hex_56.Thm_PositivityTheory_Rg_BcB_CG_isTest2J_add
-- name    : PositivityTheory.Rg.BcB.CG.isTest2J_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:38.700115+00:00
-- url     : https://prove2.me/theorems/f056df23-48ff-5cf3-8b38-c0a4d0606fca
-- title:
--   CG: is Test2 J add
-- statement:
--   The CG construction uses the is Test2 J add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousEmbInf.lean#L148-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousEmbInf.lean#L148-L166

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PSumH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.CG.isTest2J_add {φ ψ : GA E a × GA E b → ℂ} {r : ℝ} (h : IsTest2J φ r) (h' : IsTest2J ψ r) :
    IsTest2J (φ + ψ) r := by sorry
