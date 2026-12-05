-- Prove2me | Theorems.hex_63.hex_e1.Thm_QIT_Classical_blockDiagonal_mul
-- name    : QIT.Classical.blockDiagonal_mul
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:18.180103+00:00
-- url     : https://prove2.me/theorems/63e1732d-604d-5288-8be2-475c5bc9a4f2
-- title:
--   Block-diagonal reconstruction commutes with blockwise multiplication
-- statement:
--   Block-diagonal reconstruction commutes with blockwise multiplication.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Classical/CQState.lean#L265-L338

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

theorem QIT.Classical.blockDiagonal_mul (blocks₁ blocks₂ : ι → CMatrix a) :
    blockDiagonal blocks₁ * blockDiagonal blocks₂ =
      blockDiagonal (fun x => blocks₁ x * blocks₂ x) := by sorry
