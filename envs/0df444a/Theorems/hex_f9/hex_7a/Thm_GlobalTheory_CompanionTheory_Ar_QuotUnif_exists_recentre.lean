-- Prove2me | Theorems.hex_f9.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_QuotUnif_exists_recentre
-- name    : GlobalTheory.CompanionTheory.Ar.QuotUnif.exists_recentre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:18:48.601785+00:00
-- url     : https://prove2.me/theorems/f97ae75b-1587-584b-8255-1ffdf6e17ee5
-- title:
--   Quot Unif: exists recentre
-- statement:
--   The Quot Unif construction uses the exists recentre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricHeightBound.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricHeightBound.lean#L25-L52

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_3a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalForm
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_89.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundaryStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianBoundConjugateStatement
import Definitions.hex_cd.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodPointOrConjugateStatement
import Definitions.hex_a3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteGeneratingValuesStatement
import Definitions.hex_a2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExistsStatement
import Definitions.hex_13.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieMetricBoundStatement
import Definitions.hex_64.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentHolomorphicCoverStatement
import Definitions.hex_9d.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentFiniteChartsStatement
import Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif
open _root_.Metric

theorem GlobalTheory.CompanionTheory.Ar.QuotUnif.exists_recentre {n : ℕ} (a : ℕ) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ ball (0 : Fin n → ℂ) 1) :
    ∃ (a₀ : ℕ) (π : Equiv.Perm (Fin n)) (ρ₀ : ℝ), a₀ ≤ n ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ u ∈ ball (0 : Fin n → ℂ) 1,
      HodgeMetric.recentre t₀ ρ₀ π u ∈ ball (0 : Fin n → ℂ) 1 ∧
      (u ∈ Flat.punct n a₀ 1 → ∀ j : Fin n, (j : ℕ) < a → HodgeMetric.recentre t₀ ρ₀ π u j ≠ 0) := by sorry
