-- Prove2me | solution 1 for Exchangeability.Probability.integrable_indicator_comp
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-02T15:46:04.573494+00:00
-- url     : https://prove2.me/submissions/869af910-2bff-4dce-a4b6-405cd88863a0

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

set_option autoImplicit true

open scoped MeasureTheory ProbabilityTheory Topology
open MeasureTheory Filter Set Function
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Conditional Expectation API for Exchangeability Proofs

This file provides a reusable API for conditional expectations, conditional independence,
and distributional equality, designed to eliminate repeated boilerplate in the de Finetti
theorem proofs (ViaMartingale, ViaL2, ViaKoopman).

## Purpose

The exchangeability proofs repeatedly need to:
1. Show bounded indicator compositions are integrable
2. Establish conditional independence via projection properties
3. Transfer conditional expectation equalities from distributional assumptions
4. Manage typeclass instances for sub-σ-algebras

This file centralizes these patterns to keep the main proofs clean and maintainable.

## Main Components

### 1. Integrability Infrastructure
- **`integrable_indicator_comp`**: Bounded indicator composition `(1_B ∘ X)` is integrable
  - **Used in**: ViaMartingale (lines 2897, 2904), CommonEnding, multiple locations
  - **Eliminates**: Repeated `(integrable_const 1).indicator` boilerplate
  - **Key insight**: Bounded measurable functions on finite measures are always integrable

### 2. Conditional Independence (Doob's Characterization)
- **`condIndep_of_indicator_condexp_eq`**: Projection property ⇒ conditional independence
  - **Used in**: ViaMartingale conditional independence arguments
  - **Key insight**: Uses mathlib's `ProbabilityTheory.CondIndep` product formula

- **`condexp_indicator_inter_bridge`**: Indicator/set form of `ProbabilityTheory.condIndep_iff`,
  with the typeclass plumbing absorbed for ViaMartingale.lean

### 3. Distributional Equality ⇒ Conditional Expectation Equality
- **`condexp_indicator_eq_of_pair_law_eq`**: If `(Y,Z)` and `(Y',Z)` have the same law, then
  for measurable `B`:
  ```
  𝔼[1_{Y ∈ B} | σ(Z)] = 𝔼[1_{Y' ∈ B} | σ(Z)]  a.e.
  ```
  - **Used in**: `ViaMartingale.CondExpConvergence` (Y=X_m, Y'=X_k, Z=shiftRV X (m+1))
  - **Key technique**: Uniqueness of conditional expectation via integral identity

### 4. Sub-σ-algebra Infrastructure
- **`condExpWith`**: Explicit instance management wrapper
  - **Purpose**: Avoids typeclass metavariable issues in `μ[f | m]`
  - **Used in**: ViaMartingale finite-future sigma algebras
  
## Design Philosophy

**Extract patterns that:**
1. Appear 3+ times across proof files
2. Have 5+ lines of boilerplate
3. Require careful typeclass management
4. Encode reusable probabilistic insights

**Keep in main proofs:**
- Domain-specific constructions (`tailSigma`, etc.)
- Proof-specific calculations
- High-level proof architecture

## References

* Kallenberg, *Probabilistic Symmetries and Invariance Principles* (2005)
* Mathlib's conditional expectation infrastructure (`MeasureTheory.Function.ConditionalExpectation`)
* Mathlib's conditional independence (`ProbabilityTheory.CondIndep`)
-/

noncomputable section

namespace Exchangeability.Probability


/-! ### Integrability lemmas for indicators -/



/-! ### Conditional Independence (Doob's Characterization) -/



/-! ### Helper API for Sub-σ-algebras

These wrappers provide explicit instance management for conditional expectations
with sub-σ-algebras, working around Lean 4 typeclass inference issues. -/

/-! ### Stable conditional expectation wrapper

This wrapper manages typeclass instances to avoid metavariable issues
when calling `condexp` with sub-σ-algebras. -/



/-! ### Bridge lemma for indicator factorization

This adapter allows ViaMartingale.lean to use mathlib's product-formula
characterisation of `CondIndep` while managing typeclass instances correctly. -/

/-- **Product formula for conditional expectations of indicators** under conditional independence.

If `mF` and `mH` are conditionally independent given `m`, then for
`A ∈ mF` and `B ∈ mH` we have
```
μ[1_{A∩B} | m] = μ[1_A | m] · μ[1_B | m]   a.e.
```
This is the indicator/set-valued half of `ProbabilityTheory.condIndep_iff`,
wrapped here to relieve `ViaMartingale.lean` of the surrounding instance
plumbing. -/
lemma condexp_indicator_inter_bridge
    {Ω : Type*} {m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω m₀} [IsProbabilityMeasure μ]
    {m mF mH : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hmF : mF ≤ m₀) (hmH : mH ≤ m₀)
    (hCI : ProbabilityTheory.CondIndep m mF mH hm μ)
    {A B : Set Ω} (hA : MeasurableSet[mF] A) (hB : MeasurableSet[mH] B) :
    μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | m]
      =ᵐ[μ]
    (μ[A.indicator (fun _ => (1 : ℝ)) | m] *
     μ[B.indicator (fun _ => (1 : ℝ)) | m]) :=
  (ProbabilityTheory.condIndep_iff m mF mH hm hmF hmH μ).mp hCI A B hA hB

/-! ### Conditional expectation equality from distributional equality

If `(Y, Z)` and `(Y', Z)` have the same joint distribution, then their conditional
expectations given `σ(Z)` are equal. The consumer is `ViaMartingale.CondExpConvergence`. -/



/-! ### Operator-Theoretic Conditional Expectation Utilities -/

section OperatorTheoretic




end OperatorTheoretic

end Exchangeability.Probability


theorem solution
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X)
    {B : Set α} (hB : MeasurableSet B) :
    Integrable ((Set.indicator B (fun _ => (1 : ℝ))) ∘ X) μ := by
  -- Measurability of the composition
  have h_meas : Measurable ((Set.indicator B (fun _ : α => (1 : ℝ))) ∘ X) := by
    fun_prop (disch := measurability)
  
  -- Boundedness: ‖indicator ∘ X‖ ≤ 1 everywhere
  have h_bound : ∀ᵐ ω ∂μ, ‖((Set.indicator B (fun _ => (1 : ℝ))) ∘ X) ω‖ ≤ (1 : ℝ) := by
    apply ae_of_all
    intro ω
    by_cases hω : X ω ∈ B
    · simp [Function.comp, Set.indicator_of_mem hω]
    · simp [Function.comp, Set.indicator_of_notMem hω]
  
  -- Bounded measurable function on finite measure space is integrable
  exact Integrable.of_bound h_meas.aestronglyMeasurable 1 h_bound
