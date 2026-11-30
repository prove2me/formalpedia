-- Prove2me | Theorems.hex_dc.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothExt_exists_ext_of_local
-- name    : GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.exists_ext_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:04.805977+00:00
-- url     : https://prove2.me/theorems/dc9df55a-bfbf-59e2-878f-26b9c31cbd3f
-- title:
--   Smooth Ext: exists ext of local
-- statement:
--   The Smooth Ext construction uses the exists ext of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothFunctionAsDegreeZeroMetric.lean#L88-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothFunctionAsDegreeZeroMetric.lean#L88-L125

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_cd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothFunctionAsDegreeZeroMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Manifold
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
open GlobalTheory.CompanionTheory.Ar.PB.SmoothExt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.SmoothExt.exists_ext_of_local {X : Type} [TopologicalSpace X] [CompactSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : X → F}
    (hg : Continuous g) (hinj : Function.Injective g) {u : X → ℝ}
    (hloc : ∀ x₀, ∃ f : F → ℝ, (∀ᶠ w in 𝓝 (g x₀), ContDiffAt ℝ 𝕟 f w) ∧
      ∀ᶠ y in 𝓝 x₀, f (g y) = u y) :
    ∃ v : F → ℝ, ContDiff ℝ 𝕟 v ∧ ∀ x, v (g x) = u x := by sorry
