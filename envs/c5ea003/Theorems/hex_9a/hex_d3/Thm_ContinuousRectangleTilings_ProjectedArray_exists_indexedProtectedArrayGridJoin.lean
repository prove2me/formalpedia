-- Prove2me | Theorems.hex_9a.hex_d3.Thm_ContinuousRectangleTilings_ProjectedArray_exists_indexedProtectedArrayGridJoin
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_indexedProtectedArrayGridJoin
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:57:14.355503+00:00
-- url     : https://prove2.me/theorems/9ad34d83-30aa-56b7-b5f5-9cccfcd6564e
-- title:
--   Joining indexed protected array grid strips
-- statement:
--   Positive phases on a complete array grid assemble into a single positive array stage with literal union of their ports. The input carriers are exactly those in waiting rows, and each output carrier has the height prescribed by its row mode.
-- source:
--   Lean project Theorems/RectangleTilingsProtectedArrayGridStrips.lean, lines 15–92. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Spatially join protected neutral rows and literal waiting rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem ContinuousRectangleTilings.ProjectedArray.exists_indexedProtectedArrayGridJoin {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    {ι : Type} (I : Finset ι) (a : ι → Atom P) (B : HalfOpenLatticeBox 3) (axis : Fin 3)
    (width rows : ℕ) (label : ι → Fin rows) (mode : Fin rows → Option ℕ)
    (start : ℤ) (H : ℕ) (A Z : Fin rows → ArrayBoundary P movie scale)
    (ports : Fin rows → Finset (Site 4)) (hScale : 0 < scale) (hWidth : 0 < width)
    (hOuter : B.upper axis = B.lower axis + (rows : ℤ) * (width : ℤ))
    (hA : ∀ q, (A q).carriers = if (mode q).isSome then ∅ else
      (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hZ : ∀ q, (Z q).carriers = (I.filter fun p => label p = q).image (fun p => (a p).carrier))
    (hReadA : ∀ q p, p ∈ I.filter (fun p => label p = q) → mode q = none →
      (A q).height (a p).carrier = (a p).height)
    (hReadZ : ∀ q p, p ∈ I.filter (fun p => label p = q) →
      (Z q).height (a p).carrier = (mode q).getD (a p).height)
    (hStages : ∀ q, PositiveArrayStage (arrayGridStrip B axis width q.val).finsetCells
      (A q) (Z q) (ports q) start H) :
    ∃ Aall Zall : ArrayBoundary P movie scale,
      Aall.carriers = (I.filter fun p => mode (label p) = none).image (fun p => (a p).carrier) ∧
      Zall.carriers = I.image (fun p => (a p).carrier) ∧
      (∀ p ∈ I, mode (label p) = none → Aall.height (a p).carrier = (a p).height) ∧
      (∀ p ∈ I, Zall.height (a p).carrier = (mode (label p)).getD (a p).height) ∧
      PositiveArrayStage B.finsetCells Aall Zall (Finset.univ.biUnion ports) start H := by sorry
