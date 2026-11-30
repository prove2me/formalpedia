-- Prove2me | Theorems.hex_e5.hex_fc.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_cG_dil
-- name    : CompanionTheory.PlacePermOperatorBicommutantSpan.cG_dil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:53.806881+00:00
-- url     : https://prove2.me/theorems/e5fc1ef4-844f-53cc-80de-331dac0b6499
-- title:
--   Place Perm Operator Bicommutant Span: c G dil
-- statement:
--   The Place Perm Operator Bicommutant Span construction uses the c G dil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/FstarDil.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ThetaDilations/FstarDil.lean#L11-L36

import Definitions.hex_8d.hex_40.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_IntFou
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_37.hex_5b.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_FstarDil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open CompanionTheory CompanionTheory.PlacePermOperatorBicommutantSpan

theorem CompanionTheory.PlacePermOperatorBicommutantSpan.cG_dil {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {B : Matrix ι ι F}
    {ρ : InfinitePlace F → (F →+* ℝ)} {P : InfinitePlace F → Matrix ι ι ℝ} (hQ : QSetup M B ρ P) {a : F} (ha : a ≠ 0)
    (τ : InfinitePlace F → ℂ) : cG B ρ P (fun w => ((ρ w a : ℝ) : ℂ) ^ 2 * τ w) =
      ((|((Algebra.norm ℚ a : ℚ) : ℝ)|⁻¹ ^ M) ^ 2 : ℝ) * cG B ρ P τ := by sorry
