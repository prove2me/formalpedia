-- Prove2me | solution 1 for QIT.real_sum_reverse_holder_optimizer_value
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:18.051869+00:00
-- url     : https://prove2.me/submissions/80008b6f-82c7-474d-bb1b-b069bf56ca61

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]























namespace QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end QIT.Matrix








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace QIT.SchattenOrder



















end QIT.SchattenOrder

theorem solution {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hx : ∀ i, 0 ≤ x i)
    (hSpos : 0 < ∑ i, x i ^ p) :
    (∑ i, x i * (x i ^ p / (∑ j, x j ^ p)) ^ (1 - 1 / p)) =
      (∑ i, x i ^ p) ^ (1 / p) := by
  classical
  let S : ℝ := ∑ i, x i ^ p
  let r : ℝ := 1 - 1 / p
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hSpos' : 0 < S := by simpa [S] using hSpos
  have hr_mul : p * r = p - 1 := by
    dsimp [r]
    field_simp [hp_ne]
  have hpow_mul : 1 + p * r = p := by
    rw [hr_mul]
    ring
  have hterm : ∀ i, x i * (x i ^ p / S) ^ r = x i ^ p / S ^ r := by
    intro i
    have hxpow_nonneg : 0 ≤ x i ^ p := Real.rpow_nonneg (hx i) p
    calc
      x i * (x i ^ p / S) ^ r
          = x i * ((x i ^ p) ^ r / S ^ r) := by
              rw [Real.div_rpow hxpow_nonneg hSpos'.le r]
      _ = x i * (x i ^ (p * r) / S ^ r) := by
              rw [← Real.rpow_mul (hx i)]
      _ = (x i * x i ^ (p * r)) / S ^ r := by ring
      _ = x i ^ p / S ^ r := by
              congr 1
              by_cases hzero : x i = 0
              · simp [hzero, Real.zero_rpow hp_ne]
              · have hxpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hzero)
                calc
                  x i * x i ^ (p * r)
                      = x i ^ (1 : ℝ) * x i ^ (p * r) := by rw [Real.rpow_one]
                  _ = x i ^ (1 + p * r) := by
                        rw [← Real.rpow_add hxpos]
                  _ = x i ^ p := by rw [hpow_mul]
  calc
    (∑ i, x i * (x i ^ p / (∑ j, x j ^ p)) ^ (1 - 1 / p))
        = ∑ i, x i ^ p / S ^ r := by
            apply Finset.sum_congr rfl
            intro i _
            simpa [S, r] using hterm i
    _ = S / S ^ r := by
            simp [S, Finset.sum_div]
    _ = S ^ (1 / p) := by
            calc
              S / S ^ r = S ^ (1 : ℝ) / S ^ r := by rw [Real.rpow_one]
              _ = S ^ (1 - r) := by rw [Real.rpow_sub hSpos' 1 r]
              _ = S ^ (1 / p) := by
                    congr 1
                    dsimp [r]
                    ring
