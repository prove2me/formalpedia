-- Prove2me | Theorems.hex_ef.hex_21.Thm_GlobalTheory_CompanionTheory_ThetaSpan_tr_translate
-- name    : GlobalTheory.CompanionTheory.ThetaSpan.tr_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:51.374532+00:00
-- url     : https://prove2.me/theorems/ef21e8c4-3385-5f31-b974-4874c3576b59
-- title:
--   Theta Span: tr translate
-- statement:
--   The Theta Span construction uses the tr translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L373-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L373-L398

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.CompanionTheory.ThetaSpan.tr_translate (Λ : Submodule ℤ (Fin g → ℂ)) (hH : Hm.IsHermitian) {m : ℕ} (hm : 1 ≤ m)
    {θ : (Fin g → ℂ) → ℂ} (χ : Λ → ℂ)
    (hθ : ∀ (l : Λ) w, θ (w + l) =
      χ l * cexp (Real.pi * hh Hm w l + Real.pi / 2 * hh Hm l l) * θ w)
    (r w : Fin g → ℂ) (l : Λ) :
    tr Hm m θ r (w + (m : ℂ)⁻¹ • (l : Fin g → ℂ)) =
      (χ l * cexp (Real.pi * m * hh Hm w l + Real.pi / 2 * hh Hm l l)) *
        psi Hm Λ r (Multiplicative.ofAdd l) * tr Hm m θ r w := by sorry
