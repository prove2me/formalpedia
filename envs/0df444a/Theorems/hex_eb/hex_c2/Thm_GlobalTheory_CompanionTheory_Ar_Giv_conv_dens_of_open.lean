-- Prove2me | Theorems.hex_eb.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_conv_dens_of_open
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.conv_dens_of_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:12:30.503634+00:00
-- url     : https://prove2.me/theorems/ebc2ae09-f2ee-4a03-92f4-12c70b6a3a09
-- title:
--   Giv: conv dens of open
-- statement:
--   The Giv construction uses the conv dens of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvDensOfOpen.lean#L27-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvDensOfOpen.lean#L27-L131

import Mathlib
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_c7.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvDensOfOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.conv_dens_of_open {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (V : Set X) (th : Fin e → LocPot X) (ph : Fin e → X → ℝ)
    (phT : Fin e → ℝ → X → ℝ) (hB : IsOpen V) (hΘ : IsPotential A Θ)
    (hth : ∀ i, IsPotential A (th i)) (hph : ∀ i, A.SmoothOn V (ph i))
    (hT : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ i, A.Smooth (phT i t))
    (hC2 : ∀ i, ∀ j, ∀ K' ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' V, IsCompact K' →
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (phT i t ∘ (A.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (ph i ∘ (A.chart j).symm))) (nhdsWithin 0 (Set.Ioi 0)) K')
    (j : Fin A.n) (K : Set (Fin e → ℂ))
    (hK : K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' V) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun t => locDens A (fun i => th i + LocPot.ofFun (phT i t) + Θ) j)
      (locDens A (fun i => th i + LocPot.ofFun (ph i) + Θ) j) (nhdsWithin 0 (Set.Ioi 0)) K := by sorry
