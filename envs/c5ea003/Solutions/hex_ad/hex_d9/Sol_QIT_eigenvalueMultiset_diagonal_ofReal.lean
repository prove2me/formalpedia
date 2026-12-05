-- Prove2me | solution 1 for QIT.eigenvalueMultiset_diagonal_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:44.842494+00:00
-- url     : https://prove2.me/submissions/ea45273d-77cf-4962-83f2-ecef9e0f6cfb

import Definitions.hex_01.hex_31.Def_QIT_Information_Entropy_EntropyTensorPower
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/



















/-!
# Kronecker spectrum of tensor-power states

For a density state `ρ`, the eigenvalues of the IID tensor power `ρ.tensorPower n`
are exactly the `n`-fold products of the eigenvalues of `ρ`: the eigenvalue
multiset of `ρ^{⊗ n}` is the `n`-fold pairwise-product multiset of the
eigenvalue multiset of `ρ`. This is the spectral-input keystone for the
additivity of von Neumann entropy under tensor powers
[Wilde2011Qst, qit-notes.tex:1888-1920] and for the typical-subspace
analysis of the HSW classical-capacity theorem.

The proof transports the hermitian spectral theorem across the Kronecker
product: if `A = Uₐ · diag(α) · Uₐ†` and `B = U_B · diag(β) · U_B†`, then
`A ⊗ B = (Uₐ ⊗ U_B) · diag(α · β) · (Uₐ ⊗ U_B)†`, and `Uₐ ⊗ U_B` is unitary;
characteristic polynomials (hence eigenvalue multisets) are invariant under
unitary similarity.
-/



open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ## Eigenvalue multisets of Hermitian matrices -/

theorem solution (f : a → ℝ)
    (hD : (Matrix.diagonal fun i => (f i : ℂ)).IsHermitian) :
    eigenvalueMultiset hD = Multiset.map f Finset.univ.val := by
  -- Recover the eigenvalue multiset from the characteristic-polynomial roots.
  have hCpoly_roots := hD.roots_charpoly_eq_eigenvalues
  have hCpoly_diag : (Matrix.diagonal fun i => (f i : ℂ)).charpoly =
      ∏ i : a, (X - C ((f i : ℂ))) := charpoly_diagonal _
  have hCpoly_roots_diag :
      (Matrix.diagonal fun i => (f i : ℂ)).charpoly.roots =
        Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [hCpoly_diag, roots_prod]
    · simp only [roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hRootsEq :
      (Multiset.map (RCLike.ofReal ∘ hD.eigenvalues) Finset.univ.val :
        Multiset ℂ) =
        Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [← hCpoly_roots, hCpoly_roots_diag]
  have hRHSReal :
      Multiset.map (fun i => (f i : ℂ)) Finset.univ.val =
        Multiset.map (RCLike.ofReal ∘ f) Finset.univ.val := by rfl
  rw [hRHSReal] at hRootsEq
  rw [← Multiset.map_map, ← Multiset.map_map] at hRootsEq
  exact Multiset.map_injective RCLike.ofReal_injective hRootsEq
