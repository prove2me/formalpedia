-- Prove2me | solution 1 for MeasureTheory.Measure.bind_map_comm
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-01T16:37:26.131191+00:00
-- url     : https://prove2.me/submissions/559fb651-cbef-42c1-9cd5-ce3b56ff7e86

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Conditionally i.i.d. Sequences and de Finetti's Theorem

This file defines **conditionally i.i.d. sequences** and proves that they are
exchangeable. This establishes one direction of de Finetti's representation theorem:
**conditionally i.i.d. ⇒ exchangeable**.

## Main definitions

* `ConditionallyIID μ X`: A sequence `X` is conditionally i.i.d. under measure `μ` if
  there exists a probability kernel `ν : Ω → Measure α` such that coordinates are
  independent given `ν(ω)`, with each coordinate distributed as `ν(ω)`.

## Main results

* `pi_comp_perm`: Product measures are invariant under permutations of indices.
* `bind_map_comm`: Giry monad functoriality - mapping after bind equals binding mapped measures.
* `exchangeable_of_conditionallyIID`: **Conditionally i.i.d. ⇒ exchangeable**.

## The de Finetti-Ryll-Nardzewski theorem

The complete equivalence for infinite sequences is:
  **contractable ↔ exchangeable ↔ conditionally i.i.d.**

This file proves: **conditionally i.i.d. ⇒ exchangeable**

### The complete picture

- **Conditionally i.i.d. ⇒ exchangeable** (this file): Direct from definition using
  permutation invariance of product measures.
- **Exchangeable ⇒ contractable** (`Contractability.lean`): Via permutation extension.
- **Contractable ⇒ exchangeable** (`DeFinetti/Theorem.lean`): Deep result using ergodic theory.
- **Exchangeable ⇒ conditionally i.i.d.** (de Finetti's theorem): The hard direction,
  requiring the existence of a random measure (the de Finetti measure).

## Mathematical intuition

**Conditionally i.i.d.** means: "There exists a random probability measure `ν`, and
given the value of `ν`, the sequence is i.i.d. with distribution `ν`."

**Why this is exchangeable:** If we permute the indices, we're still sampling i.i.d.
from the same random distribution `ν`, so the joint distribution is unchanged.

**Example:** Pólya's urn - drawing balls with replacement where the replacement
probability depends on the urn composition. Conditionally on the limiting proportion,
the draws are i.i.d. Bernoulli.

## Implementation notes

This file uses the Giry monad structure (`Measure.bind`) to express conditioning.
The key technical ingredient is showing that permuting coordinates of a product
measure gives the same measure, which follows from `measurePreserving_piCongrLeft`.

## References

* Kallenberg, "Probabilistic Symmetries and Invariance Principles" (2005), Theorem 1.1
* Kallenberg, "Foundations of Modern Probability" (2002), Theorem 11.10 (de Finetti)
* Diaconis & Freedman, "Finite Exchangeable Sequences" (1980)
-/

open MeasureTheory ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

-- Re-export Measure.pi from mathlib for discoverability
namespace MeasureTheory.Measure

-- Measure.pi is already defined in Mathlib.MeasureTheory.Constructions.Pi
-- We just need to prove that the product of probability measures is a probability measure



/--
Product measures with identical marginals are invariant under permutations.

**Statement:** If we have a product measure where each coordinate is distributed as `ν`,
and we permute the coordinates by `σ`, we get the same measure back.

**Mathematical content:** For i.i.d. sequences, permuting the indices doesn't change
the distribution because all coordinates have the same marginal and are independent.

**Proof:** Uses mathlib's `measurePreserving_piCongrLeft`, which shows that the
permutation map is measure-preserving for product measures.

This is the key technical lemma enabling `exchangeable_of_conditionallyIID`.
-/
theorem pi_comp_perm {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] (σ : Equiv.Perm ι) :
    Measure.map (fun f : ι → α => f ∘ σ) (Measure.pi fun _ : ι => ν) =
      Measure.pi fun _ : ι => ν := by
  classical
  convert (MeasureTheory.measurePreserving_piCongrLeft
    (α:=fun _ : ι => α) (μ:=fun _ : ι => ν) (f:=σ.symm)).map_eq using 2
  ext g i
  simp [Function.comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]



end MeasureTheory.Measure

namespace Exchangeability





end Exchangeability

theorem solution {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {κ : Ω → Measure α} (hκ : Measurable κ) {f : α → β}
    (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun ω => (κ ω).map f) := by
  classical
  calc (μ.bind κ).map f
      = Measure.join (Measure.map (fun η => η.map f) (Measure.map κ μ)) := by
        simp only [Measure.bind, Measure.join_map_map hf]
    _ = Measure.join (Measure.map (fun ω => (κ ω).map f) μ) := by
        rw [Measure.map_map (Measure.measurable_map f hf) hκ]; rfl
    _ = μ.bind (fun ω => (κ ω).map f) := rfl
