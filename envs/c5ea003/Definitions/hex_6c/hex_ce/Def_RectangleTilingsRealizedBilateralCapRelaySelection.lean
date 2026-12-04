-- Prove2me | Definitions.hex_6c.hex_ce.Def_RectangleTilingsRealizedBilateralCapRelaySelection
-- name    : RectangleTilingsRealizedBilateralCapRelaySelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T10:02:33.750484+00:00
-- url     : https://prove2.me/theorems/6cce9a5a-5a71-5351-8b2f-c79727954826
-- title:
--   RectangleTilingsRealizedBilateralCapRelaySelection

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_70.hex_5b.Def_RectangleTilingsRealizedBilateralCapRelayData
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Apply the actual two-sided cap selection directly, preserving the
true left/right corner index and choosing every physical outlet once. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings

def realizedBilateralCapRelayData_of_selection {ι ν : Type} {P : Finset (Box 3)}
    (p : InsetCapRelayParameters) (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
    (I : Finset ι) (R : ι → HalfOpenLatticeBox 3) (lo hi : ℤ)
    (J : Finset ν) (foreign : ν → HalfOpenLatticeBox 3) (lowerBand upperBand : EventInterval)
    (hSides : ∀ upper : Bool,
      ∃ S : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine
        (phaseCapSideCut lo hi upper) (phaseCapSideDepth A lo hi upper) upper,
        InsetCapRelayCallback p A B S J foreign (if upper then upperBand else lowerBand)) :
    Σ (CL : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine lo (phaseCapSideDepth A lo hi false) false),
      Σ (CU : InsetLiteralCapPartition P (tailLatticeBox A) B I R p.phase p.fine hi (phaseCapSideDepth A lo hi true) true),
      RealizedBilateralCapRelayData p A B lo hi CL CU J foreign lowerBand upperBand := by
  apply Classical.choice
  obtain ⟨CL, hCL⟩ := hSides false
  obtain ⟨CU, hCU⟩ := hSides true
  obtain ⟨pack⟩ := exists_realizedBilateralCapRelayData CL CU hCL hCU
  exact ⟨⟨CL, CU, pack⟩⟩

end ContinuousRectangleTilings


