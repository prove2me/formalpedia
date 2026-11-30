-- Prove2me | Theorems.hex_f6.hex_85.Thm_Set_iInter_sigma_eq_empty_iff
-- name    : Set.iInter_sigma_eq_empty_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:36.373581+00:00
-- url     : https://prove2.me/theorems/f685ae84-ae0c-4a8d-9c9b-fcc53b6615e5
-- title:
--   Set: i Inter sigma eq empty iff
-- statement:
--   The source theorem `Set.iInter_sigma_eq_empty_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L184-L189

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pavings and compact systems

A paving of a type `𝓧` is a set of sets of `𝓧`, `p : Set (Set 𝓧)`. This file gathers the facts
about pavings and compact systems (`IsCompactSystem`, from Mathlib) that are needed to define
analytic sets with respect to a paving and to prove Choquet's capacitability theorem.

## Main definitions

* `MeasureTheory.prodSigmaDelta p q`: the countable intersections of countable unions of products
  `A ×ˢ K` with `A ∈ p` and `K ∈ q`.

## Main statements

* `isCompactSystem_finite`: the finite sets form a compact system.
* `IsCompactSystem.univ_sigma`: compact systems on the fibers of a sigma type over a finite index
  type give a compact system on the sigma type.
* `IsCompactSystem.image`: the image of a compact system by a map `f` is a compact system if its
  sets are saturated for `f`.
* `IsCompactSystem.fst_image_iInter`: if `q` is a compact system, the projection on the first
  coordinate commutes with the intersection of a decreasing sequence of finite unions of products
  `A ×ˢ K` with `K ∈ q`.

## Implementation notes

We use `IsCompactSystem`, which corresponds to the semi-compact pavings of Dellacherie and Meyer,
rather than compact pavings (the same notion with arbitrary intersections instead of countable
ones): this is sufficient for our applications and easier to work with.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


-- Backported source declarations from Mathlib at 6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b.
-- Mathlib is distributed under Apache-2.0; original source retained separately.
section CompactSystemBackport
open Set
namespace IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

variable {ι : Type*} {α : ι → Type*}

end IsCompactSystem
end CompactSystemBackport

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}

/-! ### Auxiliary lemmas about sets and pavings -/

section Aux

variable {α : Type*} {S : Set (Set α)}

end Aux

theorem Set.iInter_sigma_eq_empty_iff {𝓚 : ι → Type*} {β : Type*} (s : β → Set ι)
    (f : β → (i : ι) → Set (𝓚 i)) :
     ⋂ b, (s b).sigma (f b) = ∅ ↔ ∀ i ∈ ⋂ b, s b, ⋂ b, f b i = ∅ := by sorry
