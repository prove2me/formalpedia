-- Prove2me | solution 1 for Nonadditivity.CommonForm.ambient_nullity_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:14.76912+00:00
-- url     : https://prove2.me/submissions/faa862b2-4a50-42df-acbe-30cd4c579f92

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Definitions.hex_fe.hex_20.Def_CapacityGap_PhysicalWeyl
import Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
import Definitions.hex_5d.hex_ee.Def_CapacityGap_SchurRectangle
import Definitions.hex_de.hex_96.Def_CapacityGap_UniformRadial
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One choice of form satisfying the finite all-mask and all-use estimates. -/

open Nonadditivity
open Finset RandomForm
open scoped Classical Matrix ComplexOrder

theorem solution {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (J : UpperPairs ι → K) (s : Finset ι) :
    Module.finrank K (CoreCompletion.radical (ChartCore.matrix J).toBilin'
      (CoreCompletion.maskSpan (Pi.basisFun K ι) s)) ≤
      Module.finrank K (PrincipalMinor.restrictedRad J s) := by
  classical
  let R := CoreCompletion.radical (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun K ι) s)
  let restrict (x : R) : s → K := fun i => x.val i.val
  have off (x : R) (i : ι) (hi : i ∉ s) : x.val i=0 :=
    Pi.mem_spanSubset_iff.mp x.property.1 i hi
  have mem (x : R) : restrict x ∈ PrincipalMinor.restrictedRad J s := by
    apply LinearMap.mem_ker.mpr
    apply (Pi.basisFun K s).ext
    intro j
    have hj := x.property.2 ((Pi.basisFun K ι) j.val) (Submodule.subset_span ⟨j.val,j.property,rfl⟩)
    have hh : ∑ i : ι, x.val i * ChartCore.matrix J i j.val = 0 := by
      simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite] using hj
    have hs : (∑ i : s, x.val i.val * ChartCore.matrix J i.val j.val) =
        ∑ i : ι, x.val i * ChartCore.matrix J i j.val := by
      rw [Finset.sum_coe_sort s (f:=fun i => x.val i * ChartCore.matrix J i j.val)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [off x i hi]
    simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite,restrict] using hs.trans hh
  let f : R →ₗ[K] PrincipalMinor.restrictedRad J s :=
    { toFun := fun x => ⟨restrict x,mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i∈s
  · exact congrFun (congrArg Subtype.val h) ⟨i,hi⟩
  · rw [off x i hi,off y i hi]
