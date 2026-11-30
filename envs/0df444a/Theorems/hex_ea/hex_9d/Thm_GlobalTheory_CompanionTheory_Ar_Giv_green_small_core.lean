-- Prove2me | Theorems.hex_ea.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_green_small_core
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.green_small_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:43:49.004441+00:00
-- url     : https://prove2.me/theorems/ea9d66a3-ccb4-4fe6-bd34-d7e1c9c312dd
-- title:
--   Giv: green small core
-- statement:
--   The Giv construction uses the green small core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L239-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L239-L403

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)

theorem GlobalTheory.CompanionTheory.Ar.Giv.green_small_core (hUI : GroundTheory.Heights₂.Heights.AnalyticLimit.UniformIntegrability.Statement)
    (hTB : TailBoundStatement) {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) (hL : IsPotential A L)
    (hs : IsSection A L s) (hsnc : IsSNC A L s m W) (hnorm : ∀ y, logNormSec L s y ≤ 0)
    (L' : LocPot X) (v : X → X → ℂ) (Dg : Set X) (hL' : IsPotential A L') (hv : IsSection A L' v)
    (hsncv : IsSNC A L' v ![1] ![Dg])
    (hsncsv : IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg))
    (thS : Fin (e + 1) → LocPot X) (uS : Fin (e + 1) → ℝ → X → ℝ) (limS : Fin (e + 1) → X → ℝ)
    (Cc C₁ t₁ : ℝ) (hC₁ : 0 ≤ C₁) (ht₁ : 0 < t₁)
    (hpot : ∀ a, IsPotential A (thS a)) (hposS : ∀ a, IsPosPot A (thS a))
    (hhalf : ∀ a, IsPsh A (thS a + Θ.rsmul (-(1 / 2)))) (hsub : ∀ a x, (thS a).U x ⊆ Θ.U x)
    (hfam : ∀ a t, 0 < t → t ≤ t₁ → A.Smooth (uS a t) ∧ IsPsh A (thS a + LocPot.ofFun (uS a t)) ∧
      (∀ y, uS a t y ≤ 0) ∧ ∀ y ∉ bdry s, -C₁ * Real.log (rW L s y) ≤ uS a t y)
    (hlim : ∀ a t, 0 < t → t ≤ t₁ → ∀ y ∉ bdry s, limS a y ≤ uS a t y)
    (hnear : ∀ a t, 0 < t → t ≤ t₁ → ∀ y ∉ bdry s, rW L s y ≤ ell t →
      uS a t y ≤ limS a y + t ^ (1 / 3 : ℝ) + errE Cc t)
    (hmono : ∀ a t t', 0 < t → t ≤ t' → t' ≤ t₁ → ∀ y, uS a t y ≤ uS a t' y + Cc * errE Cc t')
    (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ t₃ : ℝ, 0 < ε₀ ∧ 0 < t₃ ∧ t₃ ≤ t₁ ∧ ∀ ε t : ℝ, 0 < ε → ε ≤ ε₀ → 0 < t → t ≤ t₃ →
      mInt A (fun i => potForm (thS i) (uS i t)) (greenEp L' v ε) ≤ η := by sorry
