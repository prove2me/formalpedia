-- Prove2me | Theorems.hex_f6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_assemble
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.assemble
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:03:08.534182+00:00
-- url     : https://prove2.me/theorems/f6ba967d-4f9d-55b6-853f-fb7e31058b11
-- title:
--   Build K: assemble
-- statement:
--   The Build K construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L171-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L171-L322

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.assemble (hPB : PullbackStatement) {κ₁ : K₁ → K} {v₁ : (Σ k, ι₁ k) → Σ k, ι k} {κ₂ : K₂ → K}
    {v₂ : (Σ k, ι₂ k) → Σ k, ι k} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} {σ : Type} [Fintype σ]
    {S₁ S₂ : AnSys D σ} (Re₁ : Realis S₁ (mCoordIdeal (y ∘ v₁))) (Re₂ : Realis S₂ (mCoordIdeal (y ∘ v₂)))
    {β : MRing ι} (hb₁ : IsBlockMap κ₁ v₁) (hb₂ : IsBlockMap κ₂ v₂) (har : IsArithVar (mCoordIdeal y) (D + 1))
    (alg₁ : AlgOver Re₁) (alg₂ : AlgOver Re₂)
    (hS : ∀ a, SameSing Re₁ Re₂ (mCoordIdeal y) κ₁ v₁ κ₂ v₂ β a a)
    {γ₁ : MRing ι₁} {c₁ : K₁ → ℕ} (hγ₁ : IsMultiHomog γ₁ c₁)
    (hz₁ : ∀ x, Re₁.π x ∈ bdry S₁.s → evC (Re₁.R.lift x x) γ₁ = 0)
    {γ₂ : MRing ι₂} {c₂ : K₂ → ℕ} (hγ₂ : IsMultiHomog γ₂ c₂)
    (hz₂ : ∀ x, Re₂.π x ∈ bdry S₂.s → evC (Re₂.R.lift x x) γ₂ = 0)
    {B : MRing ι} (hBdef : B = β * rename v₁ γ₁ * rename v₂ γ₂) {b : K → ℕ} (hB : IsMultiHomog B b)
    (hBn : B ∉ mCoordIdeal y)
    {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} {y' : (Σ k, ι' k) → Ω} {J : Ideal (MRing ι')}
    (R : AnLogRes (mCoordIdeal y') J D) (Amp : HermLine ι') (hb : IsBlockMap κ v) (hy : y' ∘ v = y)
    (har' : IsArithVar (mCoordIdeal y') (D + 1)) (hpot : IsPotential R.A (potOf R Amp))
    (hpos : IsPosPot R.A (potOf R Amp))
    (hbad : ∀ z ∈ mcPts (mCoordIdeal y'), evC z (rename v B) = 0 → z ∈ mcPts J) :
    ∃ (S : AnSys D (σ ⊕ σ)) (Re : Realis S (mCoordIdeal y')) (f g : σ → MRing ι') (d : σ → S.X → ℝ),
      Re.deg = 1 ∧ S.t₀ ≤ S₁.t₀ ∧ S.t₀ ≤ S₂.t₀ ∧
      (∀ a t, IsPullHerm (κ ∘ κ₁) (v ∘ v₁) (Re₁.line a t) (Re.line (Sum.inl a) t) ∧
        IsPullHerm (κ ∘ κ₂) (v ∘ v₂) (Re₂.line a t) (Re.line (Sum.inr a) t)) ∧
      (∀ a, IsLineIso (mCoordIdeal y') (Re.ref (Sum.inl a)).a (Re.ref (Sum.inr a)).a (f a) (g a)) ∧
      (∀ a, S.A.Smooth (d a)) ∧
      (∀ a, ∀ x ∈ S.open', S.ph (Sum.inl a) x = S.ph (Sum.inr a) x + d a x) ∧
      ∀ a x, ∀ u w : MRing ι', u * f a - w * g a ∈ mCoordIdeal y' → evC (Re.R.lift x x) u ≠ 0 →
        d a (Re.π x) = Real.log (‖evC (Re.R.lift x x) w‖ / ‖evC (Re.R.lift x x) u‖ *
          (Re.ref (Sum.inr a)).h (Re.R.lift x x) / (Re.ref (Sum.inl a)).h (Re.R.lift x x)) := by sorry
