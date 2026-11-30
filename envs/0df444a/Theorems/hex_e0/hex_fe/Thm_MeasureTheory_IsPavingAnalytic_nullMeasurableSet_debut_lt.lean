-- Prove2me | Theorems.hex_e0.hex_fe.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_debut_lt
-- name    : MeasureTheory.IsPavingAnalytic.nullMeasurableSet_debut_lt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:41:48.874794+00:00
-- url     : https://prove2.me/theorems/e0fe3c49-db79-44c6-a430-54cb6f7fad01
-- title:
--   Measure Theory Is Paving Analytic: null Measurable Set debut lt
-- statement:
--   The source theorem `MeasureTheory.IsPavingAnalytic.nullMeasurableSet_debut_lt` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L295-L305

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



section Inequalities

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

theorem MeasureTheory.IsPavingAnalytic.nullMeasurableSet_debut_lt {ι : Type*} [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι]
    {P : Measure Ω} [SFinite P] {E : Set (ι × Ω)}
    (hE : IsPavingAnalytic {t | MeasurableSet t} E) (n s : ι) :
    NullMeasurableSet {ω | debut E n ω < s} P := by sorry
