-- Prove2me | Definitions.hex_7a.hex_0a.Def_Exchangeability_DeFinetti_ViaMartingale_PairLawEquality
-- name    : Exchangeability_DeFinetti_ViaMartingale_PairLawEquality
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:58:21.981323+00:00
-- url     : https://prove2.me/theorems/7a0ad9a0-06f8-5e3a-a2cf-ed89bf49fcdf
-- title:
--   BDD library: Exchangeability DeFinetti ViaMartingale PairLawEquality
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaMartingale_PairLawEquality`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_61.hex_30.Def_Exchangeability_DeFinetti_ViaMartingale_ShiftOperations
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_63.hex_b9.Def_Exchangeability_Probability_CondIndep_Basic
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true

namespace Filter
end Filter
namespace MeasureTheory
end MeasureTheory
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/

/-!
# Pair-Law Equality from Contractability

This file proves the key pair-law equality: for a contractable sequence X,
the pair (U, W) has the same distribution as (U, W') where:
- U = first r coordinates
- W = future tail from m+1
- W' = X_r consed onto W

This is fundamental to the martingale approach proof of de Finetti's theorem.

## Main definitions

* `phi0`, `phi1` - Strictly increasing injections for contractability argument

## Main results

* `pair_law_eq_of_contractable` - The key pair-law equality (U, W) =^d (U, W')
* `condExp_indicator_eq_of_contractable` - CE drop-info via contraction
* `comap_consRV_eq_sup` - σ(consRV x t) = σ(x) ⊔ σ(t)
* `condExp_Xr_indicator_eq_of_contractable` - CE drop-info for X_r indicator

These are extracted from ViaMartingale.lean to enable modular imports.
-/

noncomputable section
open scoped MeasureTheory
open MeasureTheory Filter

namespace Exchangeability.DeFinetti.ViaMartingale

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
variable {μ : Measure Ω}

/-! ### Pair-Law Equality from Contractability

The key step: use two strictly increasing injections to show that
`(U, W) =^d (U, W')` where `W' = consRV (X r) W`.

**Setup for r ≤ m:**
- `U` := first r coordinates = `(X 0, ..., X (r-1))`
- `W` := future tail from m+1 = `shiftRV X (m+1)` = `(X (m+1), X (m+2), ...)`
- `W'` := cons of X_r onto W = `consRV (X r) W` = `(X r, X (m+1), X (m+2), ...)`

**Two increasing injections (both of length r + ∞):**
- `φ₀`: `0, 1, ..., r-1, m+1, m+2, ...` (skips indices r through m)
- `φ₁`: `0, 1, ..., r-1, r, m+1, m+2, ...` (skips indices r+1 through m)

By contractability, both give the same joint distribution. Projecting:
- `φ₀` gives `(U, W)`
- `φ₁` gives `(U, W')`

Hence `(U, W) =^d (U, W')`. Combined with `σ(W) ≤ σ(W')` from `comap_le_comap_consRV`,
Kallenberg 1.3 gives `U ⊥⊥ X_r | W`.
-/

/-- Injection φ₀ for contractability: indices 0,...,r-1, m+1, m+2, ...
    Skips indices r through m. -/
def phi0 (r m : ℕ) : ℕ → ℕ := fun n =>
  if n < r then n else n + (m - r + 1)

/-- Injection φ₁ for contractability: indices 0,...,r, m+1, m+2, ...
    Skips indices r+1 through m. -/
def phi1 (r m : ℕ) : ℕ → ℕ := fun n =>
  if n ≤ r then n else n + (m - r)

lemma phi0_strictMono (r m : ℕ) (_hr : r ≤ m) : StrictMono (phi0 r m) := by
  intro i j hij
  simp only [phi0]
  by_cases hi : i < r
  · by_cases hj : j < r
    · simp [hi, hj, hij]
    · simp only [hi, if_true, hj, if_false]
      omega
  · simp only [hi, if_false]
    have hj : ¬j < r := fun h => hi (Nat.lt_of_lt_of_le hij (Nat.le_of_lt h))
    simp only [hj, if_false]
    omega

lemma phi1_strictMono (r m : ℕ) (_hr : r ≤ m) : StrictMono (phi1 r m) := by
  intro i j hij
  simp only [phi1]
  by_cases hi : i ≤ r
  · by_cases hj : j ≤ r
    · simp [hi, hj, hij]
    · simp only [hi, if_true, hj, if_false]
      omega
  · simp only [hi, if_false]
    have hj : ¬j ≤ r := fun h => hi (Nat.le_trans (Nat.le_of_lt hij) h)
    simp only [hj, if_false]
    omega










end Exchangeability.DeFinetti.ViaMartingale


