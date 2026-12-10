-- Prove2me | Theorems.hex_e1.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_BdryChart_hodgeGram_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.BdryChart.hodgeGram_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:10:13.259277+00:00
-- url     : https://prove2.me/theorems/e1d992f6-b8d0-587a-a4b0-68060cb8554a
-- title:
--   Bdry Chart: hodge Gram iff
-- statement:
--   The Bdry Chart construction uses the hodge Gram iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartFrameGrowth.lean#L139-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryChartFrameGrowth.lean#L139-L152

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsUnitExtensionOfLogGrowth
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramPullbackIff
import Definitions.hex_4e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramBoundNearBoundaryStatement
import Definitions.hex_95.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartFrameGrowth
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {σK : KA l →+* ℂ} {n a : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.BdryChart.hodgeGram_iff (C : BdryChart Xo σK n a) {z : Fin n → ℂ} (hz : z ∈ punct n a 1)
    {x : Sp ℂ ⟶ Xo.X} (hx : x = C.pt z ≫ C.k) {m : ℕ} (u : Fin m → Fin C.g → C.R)
    (v : Fin m → (epsAt x ⟶ Xo.univ.t.G))
    (hv : ∀ i, ∃ uu : Sp (DualNumber ℂ) ⟶ C.tV.G.left, uu ≫ C.m₂.φ = (v i).left ∧
      uu ≫ C.m₁.φ = spMap (dualMap (C.ψ z)) ≫ (C.M.pt (u i)).left)
    (v' : Fin m → (epsAt (spMap (C.ψ z)) ⟶ C.t.G)) (hv' : C.IsVal z u v') (Γ : Matrix (Fin m) (Fin m) ℂ) :
    IsHodgeGram C.t.G C.t.PP.L (spMap (C.ψ z)) v' Γ ↔
      IsHodgeGram Xo.univ.t.G Xo.univ.t.PP.L x v Γ := by sorry
