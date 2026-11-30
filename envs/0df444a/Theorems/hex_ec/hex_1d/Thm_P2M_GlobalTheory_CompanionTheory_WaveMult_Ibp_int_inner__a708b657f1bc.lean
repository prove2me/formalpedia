-- Prove2me | Theorems.hex_ec.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner__a708b657f1bc
-- name    : P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner__a708b657f1bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:06.777054+00:00
-- url     : https://prove2.me/theorems/ec1ddbba-177c-5dad-9ef3-8cf086024cfd
-- title:
--   P2 M Global Theory Companion Theory Wave Mult Ibp int inner  a708b657f1bc: P2 M Global Theory Companion Theory Wave Mult Ibp int inner  a708b657f1bc
-- statement:
--   The P2 M Global Theory Companion Theory Wave Mult Ibp int inner  a708b657f1bc construction uses the P2 M Global Theory Companion Theory Wave Mult Ibp int inner  a708b657f1bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorAdjoint.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorAdjoint.lean#L52-L55

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowTSucc
import Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Ibp
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner__a708b657f1bc (hL : LgFacts) {f h : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n))
    (hh : ContDiffOn ℝ ∞ h (GLs n)) (ch : Cpt h) :
    Integrable (fun y : G n => ⟪f y.val, h y.val⟫_ℂ) μ := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveMult».«Ibp».«int_inner'» := P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner__a708b657f1bc
