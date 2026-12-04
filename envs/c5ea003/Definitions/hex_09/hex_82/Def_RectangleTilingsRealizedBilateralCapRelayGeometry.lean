-- Prove2me | Definitions.hex_09.hex_82.Def_RectangleTilingsRealizedBilateralCapRelayGeometry
-- name    : RectangleTilingsRealizedBilateralCapRelayGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T10:09:30.734397+00:00
-- url     : https://prove2.me/theorems/09826ccb-6373-5c36-be7d-2109bc0510d3
-- title:
--   RectangleTilingsRealizedBilateralCapRelayGeometry

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_59.hex_3c.Def_RectangleTilingsCapTopologyRegistryBounds
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_55.hex_fd.Def_RectangleTilingsBilateralInsetCapProducerGuards
import Definitions.hex_6c.hex_ce.Def_RectangleTilingsRealizedBilateralCapRelaySelection
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_70.hex_5b.Def_RectangleTilingsRealizedBilateralCapRelayData
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_2e.hex_ce.Def_RectangleTilingsInsetCapProducerGuardReadback
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours

/-! The selected cap data directly supplies literal producer objects,
topology registry, and every cap-side collector guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.RealizedBilateralCapRelayData

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι ν : Type} {P : Finset (Box 3)} {p : InsetCapRelayParameters}
  {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2} {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {lo hi : ℤ}
  {L : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false}
  {U : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true}
  {J : Finset ν} {foreign : ν → HalfOpenLatticeBox 3} {lowerBand upperBand : EventInterval}
  (D : RealizedBilateralCapRelayData p A B lo hi L U J foreign lowerBand upperBand)

def topologyCell (i : InsetCapProducerIndex L U) : Fin 4 → HalfOpenLatticeBox 3 :=
  capEscapeTopologyCell (insetCapProducerCorner L U i) (D.q i) (insetCapProducerCut L U i)
    (capEscapeTurnStart (D.band i) p.lead p.outputHeight (insetCapProducerUpper L U i)) p.height p.wide p.lead
    (insetCapProducerUpper L U i) (decide ((insetCapProducerCorner L U i).lower 1 = A.lower 2))

def seed (i : InsetCapProducerIndex L U) : HalfOpenLatticeBox 3 := producerWindowSeed (D.receiver i) (square p.wide (D.q i))

def producer (hFine : 0 < p.fine) (hWide : 0 < p.wide) (hB : B.IsNestedIn (tailLatticeBox A))
    (hMargin : 3 * p.fine ≤ p.margin) : InsetCapProducerIndex L U → LiteralProducer (tailLatticeBox A) := by
  intro i
  cases i with
  | inl i =>
    exact L.cornerProducer i (D.q (.inl i)) (capEscapeTurnStart (D.band (.inl i)) p.lead p.outputHeight false)
      p.height p.wide p.lead p.margin hFine hWide hB hMargin (D.left i).q_margin
  | inr i =>
    exact U.cornerProducer i (D.q (.inr i)) (capEscapeTurnStart (D.band (.inr i)) p.lead p.outputHeight true)
      p.height p.wide p.lead p.margin hFine hWide hB hMargin (D.right i).q_margin









end ContinuousRectangleTilings.RealizedBilateralCapRelayData


