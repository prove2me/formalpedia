-- Prove2me | Theorems.hex_f8.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_OrIso_val_rel
-- name    : GlobalTheory.CompanionTheory.Ar.OrIso.val_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:39.472056+00:00
-- url     : https://prove2.me/theorems/f870854c-b6ce-5579-8a40-65ca036df2a1
-- title:
--   Or Iso: val rel
-- statement:
--   The Or Iso construction uses the val rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonThree.lean#L212-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonThree.lean#L212-L268

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_7a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareSecondStatement
import Definitions.hex_6c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareFirstStatement
import Definitions.hex_74.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompareStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsDenseNonvanishingStatement
import Definitions.hex_0c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists
import Definitions.hex_2a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonThree
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrIso
variable {K₀ K₁ K : Type} [Fintype K₀] [Fintype K₁] [Fintype K] [DecidableEq K]
  {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {J : K → Type} [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.OrIso.val_rel {Ω₀ Ω₁ Ω : Type} [Field Ω₀] [Field Ω₁] [Field Ω] {κ₀ : K₀ → K} {κ₁ : K₁ → K}
    {u₀ : (Σ k, ι₀ k) → Σ k, J k} {u₁ : (Σ k, ι₁ k) → Σ k, J k}
    (hu₀ : ∀ p, (u₀ p).1 = κ₀ p.1) (hu₁ : ∀ p, (u₁ p).1 = κ₁ p.1)
    {y₀ : (Σ k, ι₀ k) → Ω₀} {y₁ : (Σ k, ι₁ k) → Ω₁} {y : (Σ k, J k) → Ω} (i₀ : Ω₀ →+* Ω) (i₁ : Ω₁ →+* Ω)
    (hy₀ : ∀ p, y (u₀ p) = i₀ (y₀ p)) (hy₁ : ∀ p, y (u₁ p) = i₁ (y₁ p))
    {a₀ : K₀ → ℤ} {a₁ : K₁ → ℤ} {s₀ : Ω₀} {s₁ : Ω₁} {f g : MRing J} {bf bg : K → ℕ}
    (hf : IsMultiHomog f bf) (hg : IsMultiHomog g bg)
    (hb : ∀ k, (bf k : ℤ) - bg k =
      (∑ k', if κ₀ k' = k then a₀ k' else 0) - ∑ k', if κ₁ k' = k then a₁ k' else 0)
    (hval : aeval y f * i₁ s₁ = aeval y g * i₀ s₀)
    {z : (Σ k, J k) → ℂ} (hz : ∀ q ∈ mCoordIdeal y, aeval z q = 0) {w₀ w₁ : ℂ}
    (h₀ : Small.HasVal y₀ a₀ s₀ (fun p => z (u₀ p)) w₀) (h₁ : Small.HasVal y₁ a₁ s₁ (fun p => z (u₁ p)) w₁) :
    aeval z f * w₁ = aeval z g * w₀ := by sorry
