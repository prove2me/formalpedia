-- Prove2me | Theorems.hex_dd.hex_fb.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_inner_norm_le
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.inner_norm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:33.640605+00:00
-- url     : https://prove2.me/theorems/ddfbd32e-dc27-56ba-8dd8-3ef6ba73fc99
-- title:
--   Damped Whittaker Gauge: inner norm le
-- statement:
--   The Damped Whittaker Gauge construction uses the inner norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L48-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L48-L87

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

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.inner_norm_le {ψ : AddChar F Circle} {f : (Fin 2 → F) → ℂ} {M : ℤ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ x, ‖f x‖ ≤ C₀) (hs : ∀ x, f x ≠ 0 → x ∈ GodementSectionLocal.box F M) (h : Fˣ) (u : F) :
    (modulus (h : F) : ℝ) * ‖∫ x, f ![u, (h : F) * x] * (ψ (-x) : ℂ) ∂selfDualMeasure ψ‖ ≤
      C₀ * (selfDualMeasure ψ).real (valBall F M) := by sorry
