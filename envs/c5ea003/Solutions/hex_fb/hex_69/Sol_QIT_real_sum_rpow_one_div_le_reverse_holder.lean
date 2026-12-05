-- Prove2me | solution 1 for QIT.real_sum_rpow_one_div_le_reverse_holder
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:17.946163+00:00
-- url     : https://prove2.me/submissions/3cc32e04-67e4-41af-a278-b40a34262c32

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
    {x w : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1)
    (hsupp : ∀ i, w i = 0 → x i = 0) :
    (∑ i, x i ^ p) ^ (1 / p) ≤
      ∑ i, x i * w i ^ (1 - 1 / p) := by
  classical
  let z : ι → ℝ := fun i => if h : w i = 0 then 0 else x i / (w i ^ (1 / p))
  have hz_nonneg : ∀ i, 0 ≤ z i := by
    intro i
    dsimp [z]
    split_ifs with _h
    · exact le_rfl
    · exact div_nonneg (hx i) (Real.rpow_nonneg (hw i) _)
  have hz_mem : ∀ i ∈ (Finset.univ : Finset ι), z i ∈ Set.Ici (0 : ℝ) := by
    intro i _
    exact hz_nonneg i
  have hconc := (Real.concaveOn_rpow (p := p) (le_of_lt hp0) (le_of_lt hp1)).le_map_sum
      (t := (Finset.univ : Finset ι)) (w := w) (p := z)
      (by intro i _; exact hw i)
      (by simpa using hwsum)
      hz_mem
  have hzsum :
      (∑ i ∈ (Finset.univ : Finset ι), w i • z i) =
        ∑ i, x i * w i ^ (1 - 1 / p) := by
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw0 : w i = 0
    · simp [z, hw0, hsupp i hw0]
    · have hwpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hw0)
      calc
        w i * z i
            = w i * (x i / w i ^ (1 / p)) := by simp [z, hw0]
        _ = x i * (w i / w i ^ (1 / p)) := by ring
        _ = x i * (w i ^ (1 : ℝ) / w i ^ (1 / p)) := by rw [Real.rpow_one]
        _ = x i * (w i ^ (1 - 1 / p)) := by
          rw [← Real.rpow_sub hwpos]
  have hpower_sum :
      (∑ i ∈ (Finset.univ : Finset ι), w i • (z i ^ p)) =
        ∑ i, x i ^ p := by
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw0 : w i = 0
    · simp [z, hw0, hsupp i hw0, Real.zero_rpow (ne_of_gt hp0)]
    · have hwpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hw0)
      have hxnonneg := hx i
      have hwpow_nonneg : 0 ≤ w i ^ (1 / p) := Real.rpow_nonneg (hw i) _
      calc
        w i * z i ^ p
            = w i * (x i / w i ^ (1 / p)) ^ p := by simp [z, hw0]
        _ = w i * (x i ^ p / (w i ^ (1 / p)) ^ p) := by
              rw [Real.div_rpow hxnonneg hwpow_nonneg]
        _ = w i * (x i ^ p / w i) := by
              rw [← Real.rpow_mul hwpos.le]
              have hp_ne : p ≠ 0 := ne_of_gt hp0
              rw [one_div_mul_cancel hp_ne, Real.rpow_one]
        _ = x i ^ p := by
              field_simp [hw0]
  have hpow_le :
      ∑ i, x i ^ p ≤
        (∑ i, x i * w i ^ (1 - 1 / p)) ^ p := by
    rw [hpower_sum, hzsum] at hconc
    simpa using hconc
  have hleft_nonneg : 0 ≤ ∑ i, x i ^ p := by
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) p
  have hright_nonneg : 0 ≤ ∑ i, x i * w i ^ (1 - 1 / p) := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hx i) (Real.rpow_nonneg (hw i) _)
  have hleftnorm_nonneg : 0 ≤ (∑ i, x i ^ p) ^ (1 / p) :=
    Real.rpow_nonneg hleft_nonneg _
  have hpow_goal :
      ((∑ i, x i ^ p) ^ (1 / p)) ^ p ≤
        (∑ i, x i * w i ^ (1 - 1 / p)) ^ p := by
    rw [one_div]
    rw [Real.rpow_inv_rpow hleft_nonneg (ne_of_gt hp0)]
    simpa [one_div] using hpow_le
  exact (Real.rpow_le_rpow_iff hleftnorm_nonneg hright_nonneg hp0).mp hpow_goal
