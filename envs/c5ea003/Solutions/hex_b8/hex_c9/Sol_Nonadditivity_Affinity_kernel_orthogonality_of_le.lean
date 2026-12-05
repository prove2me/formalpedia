-- Prove2me | solution 1 for Nonadditivity.Affinity.kernel_orthogonality_of_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:29:57.675912+00:00
-- url     : https://prove2.me/submissions/77f53ac8-7072-4d5d-a62e-2d9c4f400d41

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Even though a product of positive matrices need not be positive,
its trace is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hQ : (CFC.sqrt A).conjTranspose = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have htrace := (hB.conjTranspose_mul_mul_same (CFC.sqrt A)).trace_nonneg
  rw [Matrix.trace_mul_cycle, hQ, CFC.sqrt_mul_sqrt_self A hA.nonneg] at htrace
  exact htrace

























end Nonadditivity.AdjointPurity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

























theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr


























end Nonadditivity.Affinity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K : ℝ}
    (hdom : a.matrix ≤ K • b.matrix) (i j : d)
    (ha : 0 < a.weights i) (hb : b.weights j = 0) : mix (basis a) (basis b) i j = 0 := by
  let e (k : d) : ℝ := if k=j then 1 else 0
  let D := spectral (basis b) e
  have hD : D.PosSemidef := spectral_psd _ e (fun k => by simp [e]; split <;> norm_num)
  have hmono := trace_mono _ hD hdom
  rw [Matrix.mul_smul, Matrix.trace_smul] at hmono
  have haD : (D*a.matrix).trace.re = ∑ k, a.weights k * mix (basis a) (basis b) k j := by
    rw [Matrix.trace_mul_comm]
    have hh := spectral_pair (basis a) (basis b) a.weights e
    rw [spectral_weights] at hh
    simpa [D, e, mul_ite, ite_mul] using hh
  have hbD : (D*b.matrix).trace = 0 := by
    conv_lhs => rw [← spectral_weights b]
    unfold D spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hz : (fun k => (e k : ℂ) * (b.weights k : ℂ)) = 0 := by
      funext k
      by_cases h : k=j <;> simp_all [e]
    rw [hz, Matrix.diagonal_zero', map_zero, Matrix.trace_zero]
  rw [haD, hbD, smul_zero] at hmono
  have ht : (a.weights i * mix (basis a) (basis b) i j) ≤ 0 :=
    (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => mul_nonneg
      (a.weights_nonneg k) (show 0 ≤ mix (basis a) (basis b) k j from Complex.normSq_nonneg _)) (Finset.mem_univ i)).trans hmono
  exact le_antisymm (nonpos_of_mul_nonpos_right ht ha) (Complex.normSq_nonneg _)
