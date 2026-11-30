-- Prove2me | Theorems.hex_f8.hex_d6.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_term_le
-- name    : GlobalTheory.CompanionTheory.SW.Core.ThetaBound.term_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:10:52.799601+00:00
-- url     : https://prove2.me/theorems/f8d65005-b742-5075-a01e-9d52acdacf81
-- title:
--   Theta Bound: term le
-- statement:
--   The Theta Bound construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L157-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L157-L177

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.ThetaBound.term_le (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ))
    (P : InfinitePlace F → Matrix ι ι ℝ) (gf : Matrix ι ι (A F)) (gi : InfinitePlace F → Matrix ι ι ℝ)
    {φ : (ι → A F) → ℂ} {C₀ : ℝ} {N : ℕ} (hC₀ : 0 ≤ C₀) (hb : ∀ y, ‖φ y‖ ≤ C₀)
    (hs : ∀ y, φ y ≠ 0 → ∀ i, (N : A F) * y i ∈ Oh F) (τ : InfinitePlace F → ℂ) {c t' : ℝ}
    (hc : 0 < c) (ht' : 0 < t') (hlow : ∀ w, ∀ y : ι → ℝ, c * ‖y‖ ^ 2 ≤ y ⬝ᵥ (P w *ᵥ y))
    (hτ : ∀ w, t' ≤ (τ w).im) (x : {x : ι → F // x ≠ 0}) :
    ‖thTerm B ρ P gf gi φ τ x.1‖ₑ ≤ ENNReal.ofReal C₀ *
      Set.indicator {x : {x : ι → F // x ≠ 0} |
        ∀ i, (N : A F) * (gf *ᵥ fun j => algebraMap F (A F) (x.1 j)) i ∈ Oh F}
        (fun x => ENNReal.ofReal (Real.exp (-(Real.pi * c * t' *
          ‖(fun w => gi w *ᵥ fun j => ρ w (x.1 j) : InfinitePlace F → ι → ℝ)‖ ^ 2)))) x := by sorry
