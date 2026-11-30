-- Prove2me | Theorems.hex_e6.hex_d4.Thm_CountableSupClosed_iSup_mem_of_countable_range
-- name    : CountableSupClosed.iSup_mem_of_countable_range
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:07.364989+00:00
-- url     : https://prove2.me/theorems/e6d4d6f4-0bc3-45e1-b313-295b14a7ec7e
-- title:
--   Countable Sup Closed: i Sup mem of countable range
-- statement:
--   The source theorem `CountableSupClosed.iSup_mem_of_countable_range` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/AnalyticSetPolish.lean#L48-L55

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Prod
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
# Analytic sets of a Polish space as analytic sets for a paving

We prove that in a Polish space, the analytic sets (`MeasureTheory.AnalyticSet`, the continuous
images of `ℕ → ℕ`) are the sets that are analytic for the paving of closed sets
(`MeasureTheory.IsPavingAnalytic`).

## Main statements

* `PiNat.isCompactSystem_cylinder_inter`: the intersections of the cylinders of `Π n, E n` with a
  closed set form a compact system.
* `MeasureTheory.AnalyticSet.isPavingAnalytic_isClosed`: in a Hausdorff space, an analytic set is
  analytic for the paving of closed sets.
* `MeasureTheory.AnalyticSet.prod`: the product of two analytic sets is analytic.
* `MeasureTheory.IsPavingAnalytic.analyticSet`: in a Hausdorff space, a set that is analytic for a
  paving of analytic sets is analytic.
* `MeasureTheory.analyticSet_iff_isPavingAnalytic_isClosed`: in a Polish space, a set is analytic
  if and only if it is analytic for the paving of closed sets.

## Implementation notes

For the first direction, we write an analytic set `s` as the range of a continuous map
`f : (ℕ → ℕ) → X`. The graph of `f` is the intersection over `n` of the unions of the products
`closure (f '' C) ×ˢ C`, where `C` ranges over the cylinders of length `n`. The cylinders form a
compact system, and `s` is the projection of the graph.

For the converse, we write `s` as the projection of `⋂ n, ⋃ m, A n m ×ˢ K n m`. A point `x` is in
`s` if and only if there is `σ : ℕ → ℕ` such that `x ∈ A n (σ n)` for all `n` and the sets
`K n (σ n)` have a common point. Since the sets `K n m` belong to a compact system, the second
condition defines a closed set `S` of sequences. Hence `s` is the projection of the set
`⋂ n, ⋃ m, A n m ×ˢ {σ ∈ S | σ n = m}`, which is analytic.
-/


open Set Filter Topology

theorem CountableSupClosed.iSup_mem_of_countable_range {α ι : Type*} [CompleteLattice α]
    [Nonempty ι] {S : Set α} (hS : CountableSupClosed S) {f : ι → α} (hf : (Set.range f).Countable)
    (hfS : ∀ i, f i ∈ S) :
    ⨆ i, f i ∈ S := by sorry
