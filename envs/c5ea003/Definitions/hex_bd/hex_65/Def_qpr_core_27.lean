-- Prove2me | Definitions.hex_bd.hex_65.Def_qpr_core_27
-- name    : qpr_core_27
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-08-11T20:48:50.725+00:00
-- url     : https://prove2.me/theorems/bd65d42f-f0f8-4a19-a132-e707d45a08ea
-- title:
--   Derived fields of a rounding context
-- statement:
--   These declarations are the accessors of the rounding-context record, so that the analytic statements can be phrased in terms of a single context variable $c$ rather than a dozen separate hypotheses. First, a constructor building a context from the positivity hypotheses and the sampler and stopping data. Then the derived data: the ambient dimension $d$ as the cardinality of the global history index, the constant width and schedule functions of the single-scale protocol, the source index type (the locally sampleable tuples) together with its law, the three unit vectors $\gamma$, $\varphi$, $\psi$ attached to a source index, the branch space attached to a pair (source index, copy index), and the *actual* branch vector the protocol produces there. Nothing new is asserted here; the content is purely the naming of the fields the later estimates quantify over.
-- source:
--   OpenAI, ten-proofs, QuantumParallelRepetition.lean, https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/QuantumParallelRepetition.lean#L70109-L70233

import Definitions.hex_49.hex_ec.Def_quantum_parallel_repetition_game
import Definitions.hex_ea.hex_c9.Def_qpr_core_26
import Theorems.hex_4b.hex_87.Thm_QuantumParallelRepetition_exactAlicePurificationFamily_posSemidef
import Theorems.hex_e3.hex_f6.Thm_QuantumParallelRepetition_exactBobPurificationFamily_posSemidef
import Theorems.hex_73.hex_7e.Thm_QuantumParallelRepetition_unconditionalActualFairSourceSamplerData_of_positive
import Theorems.hex_35.hex_89.Thm_QuantumParallelRepetition_unconditionalActualFairSourceStoppingHazardData_of_positive
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace QuantumParallelRepetition

open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset

noncomputable section

open WithLp
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

open QuantumParallelRepetition.ClassicalSampling

attribute [local instance] Classical.propDecidable

def unconditionalActualFairSourceRoundingContext_of_positive
    {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (n : ℕ) (S : Strategy (G.repeat n))
    (D : Finset (Fin n))
    (remaining : 0 < (Finset.univ \ D).card)
    (positive : 0 < repeatedPostselectionMass G n S D)
    (alpha gamma : ℝ)
    (alpha_positive : 0 < alpha)
    (alpha_bounded : alpha ≤ 1)
    (gamma_positive : 0 < gamma)
    (small :
      64 * Real.sqrt (martingaleRate G n S D) +
        alpha ^ (1 / 3 : ℝ) ≤ 1)
    (failure :
      uniformRemainingFailure
        (strategyEventLaw (G.repeat n) S)
        (repeatedCoordinateWin G n) D <
          (1 - entangledValue G) / 2) :
    UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma := by
  classical
  exact {
    remaining := remaining
    positive := positive
    failure := failure
    sampler := Classical.choice
      (unconditionalActualFairSourceSamplerData_of_positive
        G n S D remaining positive gamma gamma_positive)
    stopping := Classical.choice
      (unconditionalActualFairSourceStoppingHazardData_of_positive
        G n S D remaining positive alpha alpha_positive alpha_bounded small)
  }

namespace UnconditionalActualFairSourceRoundingContext

variable {X Y A B : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {n : ℕ} {S : Strategy (G.repeat n)}
variable {D : Finset (Fin n)} {alpha gamma : ℝ}

def d (_c : UnconditionalActualFairSourceRoundingContext
    G n S D alpha gamma) : ℕ :=
  Fintype.card (ExactGlobalHistoryLocalIndex G n S D)

def width
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) : Fin 1 → ℝ :=
  fun _ => c.stopping.w

def schedule
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) : Fin c.stopping.L → Fin 1 :=
  fun _ => 0

abbrev sourceIndex
    (_c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) : Type :=
  ExactLocallySampleableTuple X Y A B D

def law
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) : sourceIndex c → ℝ :=
  exactLocallySampleableLaw G n S D

def gammaVector
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) :
    sourceIndex c → BipartiteUnitVector (d c) :=
  fun h => unconditionalExactFairGammaUnit G n S D h

def phiVector
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) :
    sourceIndex c → BipartiteUnitVector (d c) :=
  fun h => exactGlobalHistoryFinPhi G n S D h.2.2.2 h.2.2.1

def psiVector
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma) :
    sourceIndex c → EuclideanSpace ℂ (Fin (d c) × Fin (d c)) :=
  fun h => exactSourceTuplePsi G n S D h

abbrev branchSpace
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma)
    (p : sourceIndex c × Fin c.stopping.L) : Type :=
  IntegratorActualC485BranchSpace
    1 c.stopping.P c.stopping.N (d c)
    c.stopping.L c.stopping.m p.2

def actual
    (c : UnconditionalActualFairSourceRoundingContext
      G n S D alpha gamma)
    (p : sourceIndex c × Fin c.stopping.L) : branchSpace c p :=
  integratorActualC485CleanedVector
    (S := 1) (B := c.stopping.P) (N := c.stopping.N)
    (d := d c) (L := c.stopping.L) (m := c.stopping.m)
    c.stopping.Q (width c) (schedule c)
    (gammaVector c p.1) (phiVector c p.1)
    c.stopping.UA c.stopping.UB p.2

end UnconditionalActualFairSourceRoundingContext

end

end QuantumParallelRepetition


