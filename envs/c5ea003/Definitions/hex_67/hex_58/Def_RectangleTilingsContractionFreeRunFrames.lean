-- Prove2me | Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
-- name    : RectangleTilingsContractionFreeRunFrames
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:52:50.254264+00:00
-- url     : https://prove2.me/theorems/6758de77-aba3-505a-b38e-05d53f92cb8e
-- title:
--   RectangleTilingsContractionFreeRunFrames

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
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings



namespace OrientedFatFaceFrame

def restrictTangents {V : Type} {cell : V → HalfOpenLatticeBox 3} {D : ℕ} {s t : V}
    (W : OrientedFatFaceFrame cell D s t) (lo hi : Site 3)
    (hLo : ∀ j ≠ W.frame.axis, W.frame.box.lower j ≤ lo j)
    (hHi : ∀ j ≠ W.frame.axis, hi j ≤ W.frame.box.upper j) : OrientedFatFaceFrame cell D s t where
  frame :=
    { W.frame with
      box :=
        ⟨fun j => if j = W.frame.axis then W.frame.box.lower j else lo j,
          fun j => if j = W.frame.axis then W.frame.box.upper j else hi j⟩
      boxLower := by simpa only [if_pos rfl] using W.frame.boxLower
      boxUpper := by simpa only [if_pos rfl] using W.frame.boxUpper
      lowerDepth := by simpa only [if_pos rfl] using W.frame.lowerDepth
      upperDepth := by simpa only [if_pos rfl] using W.frame.upperDepth
      inset := by
        intro j hj
        obtain ⟨h₁, h₂, h₃, h₄⟩ := W.frame.inset j hj
        simp only [if_neg hj]
        exact ⟨h₁.trans (hLo j hj), h₂.trans (hLo j hj), by have hx := hHi j hj; omega,
          by have hx := hHi j hj; omega⟩ }
  incident := W.incident

end OrientedFatFaceFrame











end ContinuousRectangleTilings


