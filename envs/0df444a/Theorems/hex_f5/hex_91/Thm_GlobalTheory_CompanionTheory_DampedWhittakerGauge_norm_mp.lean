-- Prove2me | Theorems.hex_f5.hex_91.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_norm_mp
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.norm_mp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:55.873128+00:00
-- url     : https://prove2.me/theorems/f59166a7-d93a-5f26-9710-bfebf0fb1cf5
-- title:
--   Damped Whittaker Gauge: norm mp
-- statement:
--   The Damped Whittaker Gauge construction uses the norm mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L177-L181

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.norm_mp (x : Fˣ) (r : ℝ) : ‖mp x (r : ℂ)‖ = (modulus (x : F) : ℝ) ^ r := by sorry
