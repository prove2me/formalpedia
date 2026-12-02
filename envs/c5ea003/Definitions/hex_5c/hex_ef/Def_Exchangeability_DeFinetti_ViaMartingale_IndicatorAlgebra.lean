-- Prove2me | Definitions.hex_5c.hex_ef.Def_Exchangeability_DeFinetti_ViaMartingale_IndicatorAlgebra
-- name    : Exchangeability_DeFinetti_ViaMartingale_IndicatorAlgebra
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:57:59.290446+00:00
-- url     : https://prove2.me/theorems/5cef2f9c-501a-5219-9164-fea920e36981
-- title:
--   BDD library: Exchangeability DeFinetti ViaMartingale IndicatorAlgebra
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaMartingale_IndicatorAlgebra`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

namespace Exchangeability.PathSpace
end Exchangeability.PathSpace
namespace MeasureTheory
end MeasureTheory
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Indicator Algebra for Finite Cylinders

This file contains the `indProd` definition and related lemmas for working with
products of indicator functions on finite cylinders.

## Main definitions

* `indProd X r C` - Product of indicators: ∏ᵢ 𝟙_{X_i ∈ C_i}

## Main results

* `indProd_as_indicator` - indProd equals indicator of intersection
* `indProd_eq_firstRCylinder_indicator` - Connection to firstRCylinder
* `indProd_integrable` - Integrability under finite measures

These are extracted from ViaMartingale.lean to enable modular imports.
-/

noncomputable section
open scoped MeasureTheory
open MeasureTheory

namespace Exchangeability.DeFinetti.ViaMartingale

open Exchangeability.PathSpace

variable {Ω α : Type*}

/-! ## Product of indicators for finite cylinders -/

/-- Product of indicator functions for a finite cylinder on the first `r` coordinates. -/
def indProd (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) : Ω → ℝ :=
  fun ω => ∏ i : Fin r, Set.indicator (C i) (fun _ => (1 : ℝ)) (X i ω)

lemma indProd_as_indicator (X : ℕ → Ω → α) (r : ℕ) (C : Fin r → Set α) :
    indProd X r C
      = Set.indicator {ω | ∀ i : Fin r, X i ω ∈ C i} (fun _ => (1 : ℝ)) := by
  funext ω
  simp only [indProd, Set.indicator]
  split_ifs with h
  · -- ω satisfies all conditions: product equals 1
    calc ∏ i : Fin r, Set.indicator (C i) (fun _ => (1 : ℝ)) (X i ω)
        = ∏ i : Fin r, (1 : ℝ) := by congr 1; ext i; simp [Set.indicator, h i]
      _ = 1 := Finset.prod_const_one
  · -- ω doesn't satisfy all conditions
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)







end Exchangeability.DeFinetti.ViaMartingale


