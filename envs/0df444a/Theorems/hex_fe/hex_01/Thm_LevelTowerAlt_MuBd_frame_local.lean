-- Prove2me | Theorems.hex_fe.hex_01.Thm_LevelTowerAlt_MuBd_frame_local
-- name    : LevelTowerAlt.MuBd.frame_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:11.027123+00:00
-- url     : https://prove2.me/theorems/fe017d21-28e9-50e6-85de-9d38c3681a6c
-- title:
--   Mu Bd: frame local
-- statement:
--   The Mu Bd construction uses the frame local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuPotentialSmoothOffBoundary.lean#L24-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuPotentialSmoothOffBoundary.lean#L24-L64

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Definitions.hex_d4.hex_28.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuPotentialSmoothOffBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuBd
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements Asymptotics
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)

theorem LevelTowerAlt.MuBd.frame_local (τ : Ψ) (a : Fin D.nCharts) {t₀ : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ)} (hball : t₀ ∈ Metric.ball 0 1)
    {c : (k : K) → J k} {f : Ω} {b : Fin D.N → W τ} (hb : IsFrameOver D.y (D.W τ) c f b)
    (hd : InFrameDomain D.y c f ((D.chart a).γ t₀)) (l : Fin (D.h τ).m)
    (hdl : InFrameDomain D.y ((D.h τ).chart l) ((D.h τ).fr l) ((D.chart a).γ t₀)) :
    ∃ S : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ,
      (∀ p q, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => S t p q) t₀) ∧ Function.Injective (S t₀).mulVec ∧
      ∀ᶠ t in 𝓝 t₀, (D.chart a).γ t ∈ D.Xo →
        gramAt (D.h τ) b ((D.chart a).γ t) = (S t)ᴴ * (D.h τ).gram l ((D.chart a).γ t) * S t := by sorry
