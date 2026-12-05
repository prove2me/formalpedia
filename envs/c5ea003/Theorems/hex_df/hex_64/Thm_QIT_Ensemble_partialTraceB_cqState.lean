-- Prove2me | Theorems.hex_df.hex_64.Thm_QIT_Ensemble_partialTraceB_cqState
-- name    : QIT.Ensemble.partialTraceB_cqState
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:28:18.944586+00:00
-- url     : https://prove2.me/theorems/df64a9c6-bbee-5ce9-8dba-fe91ddcad311
-- title:
--   Tracing out the quantum system gives the classical distribution diag(p)
-- statement:
--   Tracing out the quantum system gives the classical distribution diag(p).
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Classical/CQState.lean#L80-L109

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

open QIT
open QIT.Ensemble

theorem QIT.Ensemble.partialTraceB_cqState (E : Ensemble ι a) :
    partialTraceB (E.cqState.matrix) = Matrix.diagonal (fun x => ((E.probs x : ℂ))) := by sorry
