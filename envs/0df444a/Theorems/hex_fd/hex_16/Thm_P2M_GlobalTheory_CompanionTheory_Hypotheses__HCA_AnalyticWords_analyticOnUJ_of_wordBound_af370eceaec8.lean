-- Prove2me | Theorems.hex_fd.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_analyticOnUJ_of_wordBound_af370eceaec8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_analyticOnUJ_of_wordBound_af370eceaec8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:04.617022+00:00
-- url     : https://prove2.me/theorems/fd16845c-179c-51b5-af4d-46aced0b7290
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words analytic On UJ of word Bound af370eceaec8: P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words analytic On UJ of word
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words analytic On UJ of word Bound af370eceaec8 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words analytic On UJ of word Bound af370eceaec8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L281-L286

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_analyticOnUJ_of_wordBound_af370eceaec8 {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε)) {v : H}
    (hs : IsSmoothVec (UJset ε) π v) (hw : WordBound (UJset ε) π v) (w : H) :
    GlobalTheory.Published.AnalyticOnUJ ε fun g => ⟪w, π g v⟫_ℂ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«AnalyticWords».«analyticOnUJ_of_wordBound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_analyticOnUJ_of_wordBound_af370eceaec8
