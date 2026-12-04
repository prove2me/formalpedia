-- Prove2me | Theorems.hex_f4.hex_8a.Thm_GlobalTheory_TopVec_tv_add_smul
-- name    : GlobalTheory.TopVec.tv_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:19:17.214571+00:00
-- url     : https://prove2.me/theorems/f48a57d8-0cf7-52b0-b1cc-0b4902ea20e7
-- title:
--   Top Vec: tv add smul
-- statement:
--   The Top Vec construction uses the tv add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopVectorAddSmulCompactCoefficients.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopVectorAddSmulCompactCoefficients.lean#L82-L90

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopVectorAddSmulCompactCoefficients
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec
open Filter Topology MeasureTheory

theorem GlobalTheory.TopVec.tv_add_smul : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : _root_.Formalism.FourierDecayAlt.M.Par) (p : _root_.Formalism.FourierDecayAlt.KB.Pl P Wp Wq) (Cb : ℝ) (a : ℂ) (H₁ H₂ : _root_.Formalism.FourierDecayAlt.B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List _root_.Formalism.FourierDecayAlt.C.Letter) (c : Fin (P.r + 1) → ℂ), _root_.Formalism.FourierDecayAlt.KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → _root_.Formalism.FourierDecayAlt.KB.CutWord P p.l0 w → _root_.Formalism.FourierDecayAlt.KB.CptCoef p.T.base H₁ → _root_.Formalism.FourierDecayAlt.KB.CptCoef p.T.base H₂ → _root_.GlobalTheory.TopVec.tv p (H₁ + a • H₂) w c = _root_.GlobalTheory.TopVec.tv p H₁ w c + a • _root_.GlobalTheory.TopVec.tv p H₂ w c := by sorry
