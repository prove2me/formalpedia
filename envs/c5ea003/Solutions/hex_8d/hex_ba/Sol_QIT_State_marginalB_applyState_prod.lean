-- Prove2me | solution 1 for QIT.State.marginalB_applyState_prod
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:37.975908+00:00
-- url     : https://prove2.me/submissions/f65e8c76-7cc7-441e-9acf-e1aa2669be37

import Definitions.hex_b9.hex_66.Def_QIT_Information_Entropy_MutualInformationDPI
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_9c.hex_c6.Thm_QIT_MatrixMap_kron_comp_apply_general
import Theorems.hex_6e.hex_90.Thm_QIT_MatrixMap_kron_idChannel_left_apply_slice
import Theorems.hex_83.hex_a6.Thm_QIT_State_marginalB_applyState_prod_id

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y z

noncomputable section

namespace Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end Matrix

namespace Channel

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The identity channel has the identity matrix map. -/
theorem idChannel_map_eq_linearMap_id :
    (idChannel α).map = (LinearMap.id : MatrixMap α α) := by
  ext X i j
  simp [idChannel, MatrixMap.ofKraus]

end Channel

namespace State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]



























end State





end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/








/-!
# Mutual information data processing

This module develops the local-channel rewrite layer needed for the
Khatri--Wilde quantum mutual information data-processing statement
[KhatriWilde2024Principles, Chapters/entropies.tex:1081-1130].
-/



open scoped ComplexOrder MatrixOrder

open QIT

universe u v w x y z



namespace QIT.Matrix

variable {α : Type u} [Fintype α] [DecidableEq α]







end QIT.Matrix

namespace QIT.Channel

variable {α : Type u} [Fintype α] [DecidableEq α]



end QIT.Channel

open QIT
open QIT.State

variable {a : Type u} {b : Type v} {c : Type w} {d : Type x}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem solution
    (ρ : State (Prod a b)) (Φ : Channel a c) (Ψ : Channel b d) :
    ((Φ.prod Ψ).applyState ρ).marginalB = Ψ.applyState ρ.marginalB := by
  let ρ' : State (Prod a d) := ((Channel.idChannel a).prod Ψ).applyState ρ
  have hseq :
      ((Φ.prod Ψ).applyState ρ) =
        ((Φ.prod (Channel.idChannel d)).applyState ρ') := by
    apply State.ext
    change MatrixMap.kron Φ.map Ψ.map ρ.matrix =
      MatrixMap.kron Φ.map (Channel.idChannel d).map
        (MatrixMap.kron (Channel.idChannel a).map Ψ.map ρ.matrix)
    have hleft : Φ.map.comp (Channel.idChannel a).map = Φ.map := by
      rw [Channel.idChannel_map_eq_linearMap_id]
      ext X i j
      rfl
    have hright : (Channel.idChannel d).map.comp Ψ.map = Ψ.map := by
      rw [Channel.idChannel_map_eq_linearMap_id]
      ext X i j
      rfl
    simpa [hleft, hright] using
      (MatrixMap.kron_comp_apply_general
        Φ.map (Channel.idChannel d).map (Channel.idChannel a).map Ψ.map ρ.matrix).symm
  rw [hseq]
  calc
    (((Φ.prod (Channel.idChannel d)).applyState ρ').marginalB) = ρ'.marginalB := by
      exact State.marginalB_applyState_prod_id ρ' Φ
    _ = Ψ.applyState ρ.marginalB := by
      -- Right-local postprocessing is handled symmetrically by tracing out the
      -- left subsystem.
      apply State.ext
      change partialTraceA (a := a) (b := d)
          (MatrixMap.kron (Channel.idChannel a).map Ψ.map ρ.matrix) =
        Ψ.map (partialTraceA (a := a) (b := b) ρ.matrix)
      ext j j'
      simp only [partialTraceA]
      let S : a → CMatrix b := fun i => fun y y' => ρ.matrix (i, y) (i, y')
      have hsum :
          (fun y y' => ∑ i : a, ρ.matrix (i, y) (i, y')) =
            ∑ i : a, S i := by
        ext y y'
        change (∑ i : a, ρ.matrix (i, y) (i, y')) =
          (∑ i : a, S i) y y'
        simp only [Matrix.sum_apply]
        rfl
      change (∑ i : a,
          MatrixMap.kron (Channel.idChannel a).map Ψ.map ρ.matrix (i, j) (i, j')) =
        Ψ.map (fun y y' => ∑ i : a, ρ.matrix (i, y) (i, y')) j j'
      rw [hsum, map_sum]
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [S] using
        (MatrixMap.kron_idChannel_left_apply_slice (a := a)
          (Φ := Ψ.map) (X := ρ.matrix) (ad := (i, j)) (ad' := (i, j')))
