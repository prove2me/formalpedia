-- Prove2me | Theorems.hex_16.hex_d4.Thm_ContinuousRectangleTilings_HalfOpenLatticeBox_exists_two_upperExitFrames_outside_contracted_hole
-- name    : ContinuousRectangleTilings.HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:08:20.166431+00:00
-- url     : https://prove2.me/theorems/16d4f929-d947-53e4-935b-4f7054d11a89
-- title:
--   Two guarded upper exit frames outside one hole
-- statement:
--   For a nested hole with enough front depth and combined side clearance, find two equal-width exit frames on the same upper face. In each axis both frames stay on a common side of the hole, and along the specified tangent axis the frames are separated by the required guard.
-- source:
--   Lean project Theorems/RectangleTilingsContractionFreeRunFrames.lean, lines 65–165. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings



namespace ContinuousRectangleTilings.OrientedFatFaceFrame



end ContinuousRectangleTilings.OrientedFatFaceFrame

theorem ContinuousRectangleTilings.HalfOpenLatticeBox.exists_two_upperExitFrames_outside_contracted_hole
    (B H : HalfOpenLatticeBox 3) (exit tangent : Fin 3) (hTan : tangent ≠ exit)
    (D : ℕ) (width guard : ℤ) (hWidth : 0 ≤ width) (hGuard : 0 ≤ guard)
    (hNested : H.IsNestedIn B) (hFront : H.upper exit + (D : ℤ) ≤ B.upper exit)
    (hSides : ∀ j ≠ exit, 2 * ((if j = tangent then 2 * width + guard else width) + 2 * (D : ℤ)) ≤
      (H.lower j - B.lower j) + (B.upper j - H.upper j)) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ L R : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        L.frame.axis = exit ∧ R.frame.axis = exit ∧
        L.frame.level = B.upper exit ∧ R.frame.level = B.upper exit ∧
        (∀ j, (L.frame.box.upper j ≤ H.lower j ∧ R.frame.box.upper j ≤ H.lower j) ∨
          (H.upper j ≤ L.frame.box.lower j ∧ H.upper j ≤ R.frame.box.lower j)) ∧
        (∀ j ≠ exit, width = L.frame.box.upper j - L.frame.box.lower j) ∧
        (∀ j ≠ exit, width = R.frame.box.upper j - R.frame.box.lower j) ∧
        L.frame.box.upper tangent + guard ≤ R.frame.box.lower tangent := by sorry
