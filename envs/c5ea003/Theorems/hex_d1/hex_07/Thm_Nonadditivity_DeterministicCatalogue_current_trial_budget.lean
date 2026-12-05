-- Prove2me | Theorems.hex_d1.hex_07.Thm_Nonadditivity_DeterministicCatalogue_current_trial_budget
-- name    : Nonadditivity.DeterministicCatalogue.current_trial_budget
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:17:15.134379+00:00
-- url     : https://prove2.me/theorems/d107ba3b-7323-50fc-9499-3639750d8830
-- title:
--   The scalar budgets for an actual completed mask, in the order used by
-- statement:
--   The scalar budgets for an actual completed mask, in the order used by
--   the word, translated-query, and retained-register estimates in Lemma S17.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueTrialBudget.lean#L38-L155

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

theorem Nonadditivity.DeterministicCatalogue.current_trial_budget (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let t := 15/Q.L
    let r := 1/Real.sqrt (m:ℝ)
    let θ := (1-Q.l)*t
    let x := ((10^6*Q.L)^4)⁻¹
    let W := Q.theta/Real.log 2
    let ellB := Q.L/Real.log 2
    let s := sharpShortfall p
    0.47 < (1-t)*(1-Q.l-r) ∧
    5.40 ≤ θ*(W-2*x)-r*ellB ∧
    0 < θ-t*r ∧
    (11.68*θ^2+s+2*θ*x+(ellB+t*W)*r)/(θ-t*r) ≤ 6*t ∧
    Real.logb 2 2.03 + r*ellB+2*s ≤ 1.03 ∧
    1.07*t*W*((1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2) ≤ 0.985 := by sorry
