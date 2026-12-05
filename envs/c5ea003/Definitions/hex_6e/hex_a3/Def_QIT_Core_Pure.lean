-- Prove2me | Definitions.hex_6e.hex_a3.Def_QIT_Core_Pure
-- name    : QIT_Core_Pure
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:37.173834+00:00
-- url     : https://prove2.me/theorems/6ea3a852-b819-5383-82ce-1fd6d4301c55
-- title:
--   Pure vectors and rank-one states
-- statement:
--   Rank-one vector kernels provide pure-state infrastructure for the purification
--   route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
--   [Gour2024Resources, BookQRT.tex:2051-2069].
--
--   The rank-one matrix kernel `|ψ⟩⟨ψ|` associated to an amplitude vector. The rank-one kernel is Hermitian. The rank-one kernel is positive semidefinite.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/Pure.lean

import Definitions.hex_cb.hex_39.Def_QIT_Core_State
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Pure vectors and rank-one states

Rank-one vector kernels provide pure-state infrastructure for the purification
route registered from [Wilde2011Qst, qit-notes.tex:10238-10290] and
[Gour2024Resources, BookQRT.tex:2051-2069].
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v

noncomputable section

variable {a : Type u}

/-- The rank-one matrix kernel `|ψ⟩⟨ψ|` associated to an amplitude vector. -/
def rankOneMatrix (ψ : a -> ℂ) : CMatrix a :=
  Matrix.vecMulVec ψ (fun i => star (ψ i))

@[simp]
theorem rankOneMatrix_apply (ψ : a -> ℂ) (i j : a) :
    rankOneMatrix ψ i j = ψ i * star (ψ j) := by
  simp [rankOneMatrix, Matrix.vecMulVec_apply]

/-- The rank-one kernel is Hermitian. -/
@[simp]
theorem rankOneMatrix_conjTranspose (ψ : a -> ℂ) :
    (rankOneMatrix ψ)ᴴ = rankOneMatrix ψ := by
  rw [rankOneMatrix, Matrix.conjTranspose_vecMulVec]
  ext i j
  simp [Matrix.vecMulVec_apply]



variable [Fintype a]

/-- The rank-one kernel is positive semidefinite. -/
theorem rankOneMatrix_pos (ψ : a -> ℂ) :
    (rankOneMatrix ψ).PosSemidef := by
  simpa [rankOneMatrix] using Matrix.posSemidef_vecMulVec_self_star ψ

/-- The trace of `|ψ⟩⟨ψ|` is the squared norm dot product. -/
@[simp]
theorem rankOneMatrix_trace (ψ : a -> ℂ) :
    (rankOneMatrix ψ).trace = ψ ⬝ᵥ (fun i => star (ψ i)) := by
  simp [rankOneMatrix]



variable [DecidableEq a]

/-- A pure vector is an amplitude vector whose rank-one kernel has trace one. -/
structure PureVector (a : Type u) [Fintype a] [DecidableEq a] where
  amp : a -> ℂ
  trace_rankOne_eq_one : (rankOneMatrix amp).trace = 1

namespace PureVector

variable (ψ : PureVector a)

/-- The state represented by a trace-normalized pure vector. -/
def state : State a where
  matrix := rankOneMatrix ψ.amp
  pos := rankOneMatrix_pos ψ.amp
  trace_eq_one := ψ.trace_rankOne_eq_one

@[simp]
theorem state_matrix :
    ψ.state.matrix = rankOneMatrix ψ.amp :=
  rfl

@[simp]
theorem state_matrix_apply (i j : a) :
    ψ.state.matrix i j = ψ.amp i * star (ψ.amp j) := by
  simp [state]



@[simp]
theorem state_matrix_conjTranspose :
    (ψ.state.matrix)ᴴ = ψ.state.matrix := by
  simp [state]



/-- Relabel a normalized pure vector along a finite basis equivalence. -/
def reindex {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) : PureVector β where
  amp := fun j => ψ.amp (e.symm j)
  trace_rankOne_eq_one := by
    calc
      (rankOneMatrix (fun j : β => ψ.amp (e.symm j))).trace =
          ∑ j : β, ψ.amp (e.symm j) * star (ψ.amp (e.symm j)) := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = ∑ i : a, ψ.amp i * star (ψ.amp i) := by
            refine Fintype.sum_equiv e.symm
              (fun j : β => ψ.amp (e.symm j) * star (ψ.amp (e.symm j)))
              (fun i : a => ψ.amp i * star (ψ.amp i)) ?_
            intro j
            simp
      _ = (rankOneMatrix ψ.amp).trace := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = 1 := ψ.trace_rankOne_eq_one

@[simp]
theorem reindex_amp {β : Type v} [Fintype β] [DecidableEq β]
    (e : a ≃ β) (j : β) :
    (ψ.reindex e).amp j = ψ.amp (e.symm j) :=
  rfl



variable {b : Type v} [Fintype b] [DecidableEq b]

/-- Product of normalized pure vectors. -/
def prod (ψ : PureVector a) (φ : PureVector b) : PureVector (Prod a b) where
  amp x := ψ.amp x.1 * φ.amp x.2
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    calc
      (fun x : Prod a b => ψ.amp x.1 * φ.amp x.2) ⬝ᵥ
          (fun x : Prod a b => star (ψ.amp x.1 * φ.amp x.2)) =
          (∑ i : a, ψ.amp i * star (ψ.amp i)) *
            (∑ j : b, φ.amp j * star (φ.amp j)) := by
            rw [dotProduct, Fintype.sum_prod_type]
            simp only [star_mul]
            calc
              (∑ x : a, ∑ y : b,
                  ψ.amp x * φ.amp y * (star (φ.amp y) * star (ψ.amp x))) =
                  ∑ x : a, (ψ.amp x * star (ψ.amp x)) *
                    (∑ y : b, φ.amp y * star (φ.amp y)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    calc
                      (∑ y : b, ψ.amp x * φ.amp y *
                          (star (φ.amp y) * star (ψ.amp x))) =
                          ∑ y : b, (ψ.amp x * star (ψ.amp x)) *
                            (φ.amp y * star (φ.amp y)) := by
                            apply Finset.sum_congr rfl
                            intro y hy
                            ring
                      _ = (ψ.amp x * star (ψ.amp x)) *
                            (∑ y : b, φ.amp y * star (φ.amp y)) := by
                            rw [Finset.mul_sum]
              _ = (∑ i : a, ψ.amp i * star (ψ.amp i)) *
                    (∑ j : b, φ.amp j * star (φ.amp j)) := by
                    rw [Finset.sum_mul]
      _ = (rankOneMatrix ψ.amp).trace * (rankOneMatrix φ.amp).trace := by
            simp [rankOneMatrix_trace, dotProduct]
      _ = 1 := by rw [ψ.trace_rankOne_eq_one, φ.trace_rankOne_eq_one, mul_one]

@[simp]
theorem prod_amp (ψ : PureVector a) (φ : PureVector b) (x : Prod a b) :
    (ψ.prod φ).amp x = ψ.amp x.1 * φ.amp x.2 := rfl



/-- IID tensor power of a normalized pure vector. -/
def tensorPower (ψ : PureVector a) : (n : ℕ) → PureVector (TensorPower a n)
  | 0 =>
      { amp := fun _ => 1
        trace_rankOne_eq_one := by
          rw [rankOneMatrix_trace]
          change (∑ _ : PUnit, (1 : ℂ) * star (1 : ℂ)) = 1
          simp }
  | n + 1 => ψ.prod (tensorPower ψ n)

@[simp]
theorem tensorPower_zero (ψ : PureVector a) :
    ψ.tensorPower 0 =
      ({ amp := fun _ : PUnit => 1
         trace_rankOne_eq_one := by
          rw [rankOneMatrix_trace]
          change (∑ _ : PUnit, (1 : ℂ) * star (1 : ℂ)) = 1
          simp } : PureVector (TensorPower a 0)) := rfl

@[simp]
theorem tensorPower_succ (ψ : PureVector a) (n : ℕ) :
    ψ.tensorPower (n + 1) = ψ.prod (ψ.tensorPower n) := rfl



/-- The density matrix of a normalized pure vector is idempotent. -/
@[simp]
theorem state_matrix_mul_self :
    ψ.state.matrix * ψ.state.matrix = ψ.state.matrix := by
  have hdot : (fun i => star (ψ.amp i)) ⬝ᵥ ψ.amp = 1 := by
    have htrace := ψ.trace_rankOne_eq_one
    rw [rankOneMatrix_trace] at htrace
    rw [dotProduct_comm]
    exact htrace
  change rankOneMatrix ψ.amp * rankOneMatrix ψ.amp = rankOneMatrix ψ.amp
  rw [rankOneMatrix, Matrix.vecMulVec_mul_vecMulVec, hdot]
  simp

end PureVector







end

end QIT


