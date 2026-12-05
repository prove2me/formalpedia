-- Prove2me | solution 1 for QIT.Classical.blockDiagonal_mul
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:22.094937+00:00
-- url     : https://prove2.me/submissions/778d941a-c999-4a43-b01d-f624a273dcb4

import Definitions.hex_89.hex_67.Def_QIT_Classical_CQState
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.NNReal.Basic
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
# Classical-quantum states from ensembles

A classical-quantum (cq) state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x is built
from a finite ensemble by block-diagonal embedding of each member state in the
classical register, instantiating the cq-state decomposition in the source
material [Tomamichel2015FiniteResources, prelim.tex:617-624].
-/



open scoped ComplexOrder MatrixOrder NNReal

open QIT

universe u v



variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace QIT.Ensemble











end QIT.Ensemble

open QIT
open QIT.Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]















variable [Fintype a] [DecidableEq a]

omit [DecidableEq a] in

theorem solution (blocks₁ blocks₂ : ι → CMatrix a) :
    blockDiagonal blocks₁ * blockDiagonal blocks₂ =
      blockDiagonal (fun x => blocks₁ x * blocks₂ x) := by
  classical
  ext xi xj
  rcases xi with ⟨x, i⟩
  rcases xj with ⟨y, j⟩
  by_cases hxy : x = y
  · subst y
    calc
      (blockDiagonal blocks₁ * blockDiagonal blocks₂) (x, i) (x, j) =
          ∑ z : ι, ∑ k : a,
            blockDiagonal blocks₁ (x, i) (z, k) *
              blockDiagonal blocks₂ (z, k) (x, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ =
          ∑ k : a,
            blockDiagonal blocks₁ (x, i) (x, k) *
              blockDiagonal blocks₂ (x, k) (x, j) := by
            rw [Finset.sum_eq_single x]
            · intro z _ hz
              apply Finset.sum_eq_zero
              intro k _
              have hxz : x ≠ z := fun h => hz h.symm
              have hleft :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₁ hxz) i) k
              simp [block] at hleft
              simp [hleft]
            · simp
      _ = ∑ k : a, blocks₁ x i k * blocks₂ x k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hleft :=
              congrFun (congrFun (blockDiagonal_block_self blocks₁ x) i) k
            have hright :=
              congrFun (congrFun (blockDiagonal_block_self blocks₂ x) k) j
            simpa [block] using congrArg₂ (fun u v => u * v) hleft hright
      _ = (blocks₁ x * blocks₂ x) i j := by
            rw [Matrix.mul_apply]
      _ = blockDiagonal (fun x => blocks₁ x * blocks₂ x) (x, i) (x, j) := by
            have hblock :=
              congrFun (congrFun
                (blockDiagonal_block_self (fun x => blocks₁ x * blocks₂ x) x) i) j
            simpa [block] using hblock.symm
  · calc
      (blockDiagonal blocks₁ * blockDiagonal blocks₂) (x, i) (y, j) =
          ∑ z : ι, ∑ k : a,
            blockDiagonal blocks₁ (x, i) (z, k) *
              blockDiagonal blocks₂ (z, k) (y, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro z _
            by_cases hzx : z = x
            · subst z
              apply Finset.sum_eq_zero
              intro k _
              have hright :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₂ hxy) k) j
              simp [block] at hright
              simp [hright]
            · apply Finset.sum_eq_zero
              intro k _
              have hxz : x ≠ z := fun h => hzx h.symm
              have hleft :=
                congrFun (congrFun (blockDiagonal_block_ne blocks₁ hxz) i) k
              simp [block] at hleft
              simp [hleft]
      _ = blockDiagonal (fun x => blocks₁ x * blocks₂ x) (x, i) (y, j) := by
            have hblock :=
              congrFun (congrFun
                (blockDiagonal_block_ne (fun x => blocks₁ x * blocks₂ x) hxy) i) j
            simpa [block] using hblock.symm
