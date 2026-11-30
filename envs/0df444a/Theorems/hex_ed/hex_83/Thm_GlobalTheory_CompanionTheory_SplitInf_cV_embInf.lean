-- Prove2me | Theorems.hex_ed.hex_83.Thm_GlobalTheory_CompanionTheory_SplitInf_cV_embInf
-- name    : GlobalTheory.CompanionTheory.SplitInf.cV_embInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:47:16.772054+00:00
-- url     : https://prove2.me/theorems/ed833ebb-5514-4bd2-93ef-434ce770ebf1
-- title:
--   Split Inf: c V emb Inf
-- statement:
--   The Split Inf construction uses the c V emb Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L164-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L164-L174

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Classical

theorem GlobalTheory.CompanionTheory.SplitInf.cV_embInf (v w : InfinitePlace E) (y : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (cV w) (embInf n v y) = if w = v then y else 1 := by sorry
