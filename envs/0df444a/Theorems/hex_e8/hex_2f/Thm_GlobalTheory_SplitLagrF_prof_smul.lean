-- Prove2me | Theorems.hex_e8.hex_2f.Thm_GlobalTheory_SplitLagrF_prof_smul
-- name    : GlobalTheory.SplitLagrF.prof_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:39.704069+00:00
-- url     : https://prove2.me/theorems/e82f29f0-7e0a-54c5-8bd0-bba89e68143b
-- title:
--   Split Lagr F: prof smul
-- statement:
--   The Split Lagr F construction uses the prof smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SmulMemConjHalf.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/SmulMemConjHalf.lean#L99-L102

import Mathlib
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Definitions.hex_c0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralNeZeroOfCocompact
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
  {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.SplitLagrF.prof_smul (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT)) (c : ℂ) (f : WOF F E nS (nT + nT) → ℂ)
    (y : WOF F E nS nT) : prof σ JS JT ξ₀ ψ ν 𝓕 (c • f) y = c * prof σ JS JT ξ₀ ψ ν 𝓕 f y := by sorry
