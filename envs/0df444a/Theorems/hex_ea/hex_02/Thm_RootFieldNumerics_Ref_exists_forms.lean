-- Prove2me | Theorems.hex_ea.hex_02.Thm_RootFieldNumerics_Ref_exists_forms
-- name    : RootFieldNumerics.Ref.exists_forms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:14.097171+00:00
-- url     : https://prove2.me/theorems/ea02fe8c-5ea8-5ca6-a91f-10f7d3abd66c
-- title:
--   Ref: exists forms
-- statement:
--   The Ref construction uses the exists forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DivCycleEqZeroOfNotMemZ.lean#L381-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DivCycleEqZeroOfNotMemZ.lean#L381-L410

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_3d.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)

theorem RootFieldNumerics.Ref.exists_forms {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (hB : Birational y) (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) (a : K → ℤ) {u : Ω} (hu : u ≠ 0) :
    ∃ (f g : MRing ι) (df dg : K → ℕ), IsMultiHomog f df ∧ IsMultiHomog g dg ∧ f ∉ mCoordIdeal y ∧
      g ∉ mCoordIdeal y ∧ (∀ k, (df k : ℤ) - dg k = a k) ∧ aeval y f = u * aeval y g := by sorry
