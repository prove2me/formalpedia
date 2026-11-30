-- Prove2me | Theorems.hex_f4.hex_37.Thm_P2M_GlobalTheory_CompanionTheory_SplitInf_thetaR_one__b7178710290a
-- name    : P2M_GlobalTheory_CompanionTheory_SplitInf_thetaR_one__b7178710290a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:53.694363+00:00
-- url     : https://prove2.me/theorems/f437a5ba-bdc7-53dc-af8c-da3296d7e890
-- title:
--   P2 M Global Theory Companion Theory Split Inf theta R one  b7178710290a: P2 M Global Theory Companion Theory Split Inf theta R one  b7178710290a
-- statement:
--   The P2 M Global Theory Companion Theory Split Inf theta R one  b7178710290a construction uses the P2 M Global Theory Companion Theory Split Inf theta R one  b7178710290a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L115-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L115-L115

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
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

theorem P2M_GlobalTheory_CompanionTheory_SplitInf_thetaR_one__b7178710290a {A : Type} [CommRing A] (σ : A →+* A) : thetaR σ n 1 = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitInf».«thetaR_one'» := P2M_GlobalTheory_CompanionTheory_SplitInf_thetaR_one__b7178710290a
