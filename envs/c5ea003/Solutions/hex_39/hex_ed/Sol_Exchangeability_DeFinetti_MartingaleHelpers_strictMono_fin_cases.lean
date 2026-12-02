-- Prove2me | solution 1 for Exchangeability.DeFinetti.MartingaleHelpers.strictMono_fin_cases
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-12-01T16:34:15.468876+00:00
-- url     : https://prove2.me/submissions/8e893fe1-c294-4d5b-b6e0-68d6e85e68f1

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Basic
import Mathlib.Data.Real.Basic
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Helper Lemmas for Martingale-based de Finetti Proof

This file contains technical helper lemmas extracted from `ViaMartingale.lean`.
These are general-purpose utilities for:
- Comap (pullback σ-algebra) operations
- Sequence shifting and manipulation
- Finset ordering and monotonicity
- Indicator algebra

## Main sections

* `ComapTools`: Comap σ-algebra utilities
* `SequenceShift`: Sequence shifting operations
* `FinsetOrder`: Finset ordering and strict monotonicity lemmas
* `IndicatorAlgebra`: Helper lemmas for indicator functions
-/

noncomputable section
open scoped MeasureTheory

namespace Exchangeability
namespace DeFinetti
namespace MartingaleHelpers

open MeasureTheory

section SequenceShift

variable {β : Type*} [MeasurableSpace β]

/-- Shift a sequence by dropping the first `d` entries. -/
def shiftSeq (d : ℕ) (f : ℕ → β) : ℕ → β := fun n => f (n + d)

@[fun_prop]
lemma measurable_shiftSeq {d : ℕ} :
    Measurable (shiftSeq (β:=β) d) := by
  unfold shiftSeq; fun_prop

end SequenceShift

section FinsetOrder

open Finset





end FinsetOrder

section IndicatorAlgebra

/-- The product of two indicator functions equals the indicator of their intersection. -/
lemma indicator_mul_indicator_eq_indicator_inter
    {Ω : Type*} [MeasurableSpace Ω]
    (A B : Set Ω) (c d : ℝ) :
    (A.indicator (fun _ => c)) * (B.indicator (fun _ => d))
      = (A ∩ B).indicator (fun _ => c * d) := by
  ext ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;>
    simp [Set.indicator, hA, hB, Set.mem_inter_iff]

/-- Indicator function composed with preimage. -/
lemma indicator_comp_preimage
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (f : Ω → α) (B : Set α) (c : ℝ) :
    (B.indicator (fun _ => c)) ∘ f = (f ⁻¹' B).indicator (fun _ => c) := by
  ext ω
  simp only [Function.comp_apply, Set.indicator, Set.mem_preimage]
  rfl



end IndicatorAlgebra

end MartingaleHelpers
end DeFinetti
end Exchangeability

theorem solution
    {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) {a : ℕ}
    (ha : ∀ i, a < f i) :
    StrictMono (Fin.cases a (fun i => f i)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using ha j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have : (Fin.succ i : Fin (n + 1)).1 < 0 := Fin.lt_def.mp hij
      exact absurd this (Nat.not_lt.mpr (Nat.zero_le _))
    | succ j =>
      have hij' : i < j := (Fin.succ_lt_succ_iff).1 hij
      simpa using hf hij'
