-- Prove2me | Theorems.hex_de.hex_b7.Thm_ExPostPrivacy_optimal_overlap_potential
-- name    : ExPostPrivacy.optimal_overlap_potential
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T05:38:31.358896+00:00
-- url     : https://prove2.me/theorems/deb701d8-4915-57ba-9996-76eb91649bc4
-- title:
--   A monotone separately linear overlap bound for optimal composition
-- statement:
--   For nonnegative privacy parameters and failure probabilities in the unit interval, there is a measurable lower bound for the overlap of two products on the two-sided likelihood ratio cones. It is monotone and separately linear in each pair with nonnegative coefficients, and at the starting masses it dominates one minus the optimal failure probability. This optimal failure probability is nonnegative.
-- source:
--   Finite algebra supporting the concurrent composition result of Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 1. The cone decomposition is a separate supporting argument.

import Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem optimal_overlap_potential {k : ℕ} (ε δ : Fin k → ℝ) (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1) (E : ℝ) (hE : 0 ≤ E) :
    0 ≤ optimalDelta ε δ E ∧ ∃ F : (Fin k → ℝ≥0∞) → (Fin k → ℝ≥0∞) → ℝ≥0∞, Measurable (Function.uncurry F) ∧
    ENNReal.ofReal (1-optimalDelta ε δ E) ≤ F (fun i => ENNReal.ofReal (1-δ i)) (fun i => ENNReal.ofReal (1-δ i)) ∧
    (∀ u v u' v' : Fin k → ℝ≥0∞,
      (∀ i, u i ≠ ⊤ ∧ v i ≠ ⊤ ∧ u i ≤ ENNReal.ofReal (Real.exp (ε i)) * v i ∧ v i ≤ ENNReal.ofReal (Real.exp (ε i)) * u i) →
      (∀ i, u' i ≠ ⊤ ∧ v' i ≠ ⊤ ∧ u' i ≤ ENNReal.ofReal (Real.exp (ε i)) * v' i ∧ v' i ≤ ENNReal.ofReal (Real.exp (ε i)) * u' i) →
      u ≤ u' → v ≤ v' → F u v ≤ F u' v') ∧
    ∀ u v, (∀ i, u i ≠ ⊤ ∧ v i ≠ ⊤ ∧ u i ≤ ENNReal.ofReal (Real.exp (ε i)) * v i ∧ v i ≤ ENNReal.ofReal (Real.exp (ε i)) * u i) →
    F u v ≤ (∏ i, u i) ⊓ (ENNReal.ofReal (Real.exp E) * ∏ i, v i) ∧
    ∀ i, ∃ a b : ℝ≥0∞, ∀ s t : ℝ≥0∞, s ≠ ⊤ → t ≠ ⊤ → s ≤ ENNReal.ofReal (Real.exp (ε i)) * t →
      t ≤ ENNReal.ofReal (Real.exp (ε i)) * s → F (Function.update u i s) (Function.update v i t) = a*s + b*t := by sorry

end ExPostPrivacy
