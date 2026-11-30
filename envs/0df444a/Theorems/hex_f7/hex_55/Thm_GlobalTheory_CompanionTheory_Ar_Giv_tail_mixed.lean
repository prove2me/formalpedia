-- Prove2me | Theorems.hex_f7.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tail_mixed
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.tail_mixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:38.161312+00:00
-- url     : https://prove2.me/theorems/f7558ddc-2be7-483d-941f-c7bfc5816e86
-- title:
--   Giv: tail mixed
-- statement:
--   The Giv construction uses the tail mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L132-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedMeasureConvergenceSnc.lean#L132-L176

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.tail_mixed (hTB : TailBoundStatement) {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (A : FinHolAtlas n Y) (L : LocPot Y) (s : Y → Y → ℂ) {r : ℕ}
    (m : Fin r → ℕ) (W : Fin r → Set Y) (hL : IsPotential A L) (hs : IsSection A L s)
    (hsnc : IsSNC A L s m W) (hnorm : ∀ y, logNormSec L s y ≤ 0) (P : Fin n → LocPot Y)
    (Om : LocPot Y) (hP : ∀ i, IsPotential A (P i)) (hPp : ∀ i, IsPosPot A (P i))
    (hOm : IsPotential A Om) (hOmp : IsPosPot A Om) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ b : ℕ, b ≤ n → ∀ (uu : Fin n → Y → ℝ) (T : Fin n → LocPot Y),
      (∀ i, A.Smooth (uu i)) → (∀ i, IsPsh A (P i + LocPot.ofFun (uu i))) →
      (∀ i, ∀ y ∉ bdry s, -C₁ * Real.log (rW L s y) ≤ uu i y ∧ uu i y ≤ 0) →
      (∀ i : Fin n, (i : ℕ) < b → ∀ x y, (T i).φ x y = (P i).φ x y + uu i y) →
      (∀ i : Fin n, ¬ (i : ℕ) < b → ∀ x y, (T i).φ x y = Om.φ x y) →
      TailLogBound A (bdry s)ᶜ (rW L s) T CE := by sorry
