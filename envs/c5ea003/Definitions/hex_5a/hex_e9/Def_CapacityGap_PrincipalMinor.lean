-- Prove2me | Definitions.hex_5a.hex_e9.Def_CapacityGap_PrincipalMinor
-- name    : CapacityGap_PrincipalMinor
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:35.535032+00:00
-- url     : https://prove2.me/theorems/5ae9d77e-4bce-5138-a326-7fd545caf8a7
-- title:
--   Uniform bounds on the nullities of all coordinate restrictions
-- statement:
--   Uniform bounds on the nullities of all coordinate restrictions.
--   A pair of disjoint information sets within a single radical forces a unique
--   completion of their rectangular cross-block after the other entries are fixed.
--
--   Radical in the coordinates actually belonging to the mask. A subrectangle whose two sets of coordinates can be prescribed jointly on the radical of the restriction.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PrincipalMinor.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
import Definitions.hex_17.hex_52.Def_CapacityGap_ListRecovery
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/
noncomputable section
namespace Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

/-- Radical in the coordinates actually belonging to the mask. -/
def restrictedRad (J : UpperPairs ι → K) (s : Finset ι) : Submodule K (s → K) :=
  LinearMap.ker ((matrix J).submatrix Subtype.val Subtype.val : Matrix s s K).toBilin'

/-- A subrectangle whose two sets of coordinates can be prescribed jointly
on the radical of the restriction. -/
def HasPivots (J : UpperPairs ι → K) (s : Finset ι) (a b : Finset s) : Prop :=
  Function.Surjective (fun x : restrictedRad J s =>
    ((fun i : a => x.val i.val), (fun j : b => x.val j.val)))

 def coord {s : Finset ι} (a : Finset s) : a ↪ ι :=
  ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

omit [Fintype ι] [LinearOrder ι] in
 theorem apart {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (i : a) (j : b) : Nonadditivity.PrincipalMinor.coord a i ≠ Nonadditivity.PrincipalMinor.coord b j := by
  intro he
  have h : i.val = j.val := Subtype.ext he
  exact Finset.disjoint_left.mp hab i.property (h ▸ j.property)













end Nonadditivity.PrincipalMinor


