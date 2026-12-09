-- Prove2me | Theorems.hex_f4.hex_a9.Thm_Noba2021_Bridges_originalBarrierFiniteGeneratorLedger
-- name    : Noba2021.Bridges.originalBarrierFiniteGeneratorLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:41:53.495801+00:00
-- url     : https://prove2.me/theorems/f4a910e8-a28f-550c-baa3-bbc9d205c0ce
-- title:
--   Exact finite-horizon generator ledger for the unsmoothed barrier payoff
-- statement:
--   Pass from the smooth controlled ledger to the original payoff using right generator averaging, uniform payoff convergence, and the vanishing lower correction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.originalBarrierFiniteGeneratorLedger {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q x β : ℝ) (hq : 0<q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (b T : ℝ≥0) (hT : 0<T)
    (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 (b:ℝ))
    (w d e : ℝ → ℝ) (hw : Slopes w β) (hC : Cline1 w d) (hC' : ¬BV M → Cline2 w d e)
    (a : ℝ) (ha : a≤(b:ℝ)) (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (hLower : ∀ z≤0,w z=w 0+β*z)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hGen : ∀ t>0,g t=generator M w d e t-q*w t)
    (hGR : ∀ t≥0, ContinuousWithinAt g (Ici t) t)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ t∈Icc (0:ℝ) B, |g t| ≤ C)
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=(b:ℝ)) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
      (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
      (∀ t≥0,Y (ω,t)∈Icc 0 (b:ℝ)) ∧ π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x)
    (hAt : Tendsto (fun t : ℝ => (w t-w 0)/t) (𝓝[>] 0) (𝓝 β) ∨
      ∀ᵐ ω ∂P, ∃ S : Set ℝ,S.Countable ∧ ((B ω).measure.restrict (Ioc 0 (T:ℝ))) Sᶜ=0) :
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    Real.exp (-q*(T:ℝ))*(∫ ω,w (Y (ω,(T:ℝ))) ∂P)-w x+V π.L-β*V π.R =
      ∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by sorry
