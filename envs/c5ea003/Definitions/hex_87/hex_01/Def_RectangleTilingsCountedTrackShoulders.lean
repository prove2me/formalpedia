-- Prove2me | Definitions.hex_87.hex_01.Def_RectangleTilingsCountedTrackShoulders
-- name    : RectangleTilingsCountedTrackShoulders
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:54:45.457166+00:00
-- url     : https://prove2.me/theorems/8701791d-e8e9-525d-9654-368d51c35b27
-- title:
--   RectangleTilingsCountedTrackShoulders

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_72.hex_4d.Def_RectangleTilingsMarkedCutClusters
import Definitions.hex_ca.hex_ef.Def_RectangleTilingsTwoScaleCutCompression

/-! The compact shoulders have uniformly bounded widths. Their actual
images grow on both sides without moving a raw track cut. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings



structure CountedTrackShoulder {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    (C : TwoScaleCutCompression S M small large threshold shoulder) (padding : ℕ) (u v : ℤ) where
  cluster : MarkedCutCluster S threshold u v
  lower : ℤ
  upper : ℤ
  lowerOffset : (padding : ℤ) ≤ C.compressed cluster.lower - lower ∧
    C.compressed cluster.lower - lower < (padding : ℤ) + M
  upperOffset : (padding : ℤ) ≤ upper - C.compressed cluster.upper ∧
    upper - C.compressed cluster.upper < (padding : ℤ) + M
  lower_near : C.compressed cluster.leftBefore < lower
  upper_near : upper < C.compressed cluster.rightAfter
  lowerActual : (shoulder : ℤ) ≤ u - C.stretch lower
  upperActual : (shoulder : ℤ) ≤ C.stretch upper - v
  lowerPeriod : (M : ℤ) ∣ u - C.stretch lower
  upperPeriod : (M : ℤ) ∣ C.stretch upper - v
  width : 2 * (padding : ℤ) ≤ upper - lower ∧
    upper - lower ≤ S.card * ((small : ℤ) + M) + 2 * ((padding : ℤ) + M)





end ContinuousRectangleTilings


