-- Prove2me | Theorems.hex_fb.hex_c1.Thm_P2M_LevelTowerAlt_Comparison__term_zero_e0a132074854
-- name    : P2M_LevelTowerAlt_Comparison__term_zero_e0a132074854
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:02.341706+00:00
-- url     : https://prove2.me/theorems/fbc1ef98-f314-5e91-8bef-eb44f5d7bb82
-- title:
--   P2 M Level Tower Alt Comparison  term zero e0a132074854: P2 M Level Tower Alt Comparison  term zero e0a132074854
-- statement:
--   The P2 M Level Tower Alt Comparison  term zero e0a132074854 construction uses the P2 M Level Tower Alt Comparison  term zero e0a132074854 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviShift.lean#L35-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviShift.lean#L35-L115

import Mathlib
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_ae.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHoldsStatement
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_9b.hex_d0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]

theorem P2M_LevelTowerAlt_Comparison__term_zero_e0a132074854 (A : FinHolAtlas e X) (Θ : Fin e → LocPot X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X) (hΘ : ∀ i, IsPotential A (Θ i)) (hΘp : ∀ i, IsPosPot A (Θ i)) (hL : IsPotential A L)
    (hs : IsSection A L s) (hsnc : IsSNC A L s m W) (hle : ∀ y, logNormSec L s y ≤ 0) (C₁ C₆ : ℝ) (hC₁ : 0 ≤ C₁)
    (u : ℝ → Fin e → X → ℝ) (g : ℝ → X → ℝ)
    (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, A.Smooth (u t i)) ∧ (∀ i, IsPsh A (Θ i + LocPot.ofFun (u t i))) ∧
      ∀ i, ∀ y ∉ bdry s, -C₁ * Real.log (rW L s y) ≤ u t i y ∧ u t i y ≤ 0)
    (hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (g t) ∧ ∀ y ∉ bdry s, |g t y| ≤ C₆ * Real.log (rW L s y))
    (hg0 : ∀ K ⊆ (bdry s)ᶜ, IsCompact K → TendstoUniformlyOn g (fun _ => 0) (𝓝[>] 0) K) :
    Tendsto (fun t => mInt A (fun i => Θ i + LocPot.ofFun (u t i)) (g t)) (𝓝[>] 0) (𝓝 0) := by sorry

alias «LevelTowerAlt».«Comparison₂».«term_zero» := P2M_LevelTowerAlt_Comparison__term_zero_e0a132074854
