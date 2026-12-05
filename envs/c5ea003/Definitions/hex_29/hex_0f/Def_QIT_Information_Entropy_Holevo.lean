-- Prove2me | Definitions.hex_29.hex_0f.Def_QIT_Information_Entropy_Holevo
-- name    : QIT_Information_Entropy_Holevo
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:13.31705+00:00
-- url     : https://prove2.me/theorems/290fec52-4d0e-5101-862e-b183460be6dc
-- title:
--   Holevo information
-- statement:
--   The Holevo information chi(E) of an ensemble and the dimension bound
--   chi <= log2(dim B).
--
--   [Wilde2011Qst, qit-notes.tex:19441-19448].
--
--   The Holevo information chi(E) of an ensemble. The Holevo information is the entropy of the average state minus the average entropy. Relabeling the finite classical index leaves Holevo information unchanged.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/Holevo.lean

import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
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
# Holevo information

The Holevo information chi(E) of an ensemble and the dimension bound
chi <= log2(dim B).

[Wilde2011Qst, qit-notes.tex:19441-19448].
-/


namespace QIT

universe u v w

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]

namespace Ensemble

/-- The Holevo information chi(E) of an ensemble. -/
def holevoInformation (E : Ensemble ι a) : ℝ :=
  State.vonNeumann E.averageState
    - ∑ i, (E.probs i).toReal * State.vonNeumann (E.states i)

/-- The Holevo information is the entropy of the average state minus the
average entropy. -/
theorem holevoInformation_def (E : Ensemble ι a) :
    E.holevoInformation =
      State.vonNeumann E.averageState
        - ∑ i, (E.probs i).toReal * State.vonNeumann (E.states i) := by
  rfl

/-- Relabeling the finite classical index leaves Holevo information unchanged. -/
@[simp]
theorem relabelIndex_holevoInformation {κ : Type w} [Fintype κ]
    (E : Ensemble ι a) (e : κ ≃ ι) :
    (E.relabelIndex e).holevoInformation = E.holevoInformation := by
  rw [holevoInformation_def, holevoInformation_def, relabelIndex_averageState]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)





end Ensemble

end

end QIT


