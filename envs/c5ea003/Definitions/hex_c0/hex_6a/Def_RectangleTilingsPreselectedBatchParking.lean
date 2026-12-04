-- Prove2me | Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
-- name    : RectangleTilingsPreselectedBatchParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:02:53.328788+00:00
-- url     : https://prove2.me/theorems/c06aa7f3-8124-5a98-acaa-c53f9db480ee
-- title:
--   RectangleTilingsPreselectedBatchParking

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace

/-! An actual emitted batch uses its own keys in the fixed parking bank. -/
set_option autoImplicit false
set_option maxHeartbeats 7800000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open ProjectedArray
open scoped Classical

variable {ι κ ν : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
  {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}

/-- The same exact envelopes can be used with a smaller numerical gap
when a local connector needs less clearance than the exterior atlas. -/
def withGap (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (localGap : ℕ) (hGap : localGap ≤ gap) :
    PreselectedTransverseLanes mesh phase B I J O side localGap margin where
  box := L.box
  nested := L.nested
  normal_lower := L.normal_lower
  normal_upper := L.normal_upper
  transverse_width := L.transverse_width
  transverse_phase := L.transverse_phase
  transverse_margin := L.transverse_margin
  clears_obstacles := fun p hp q hq => (L.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGap)
  separated := fun p hp q hq hne => (L.separated hp hq hne).lower_gap (Int.ofNat_le.mpr hGap)

def pullbackKeys (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (S : Finset ν) (key : ν ↪ ι) (hKey : ∀ q ∈ S, key q ∈ I) :
    PreselectedTransverseLanes mesh phase B S J O side gap margin where
  box := fun q => L.box (key q.1, q.2)
  nested := fun q hq => L.nested (key q.1, q.2) (hKey q.1 hq)
  normal_lower := fun q hq => L.normal_lower (key q.1, q.2) (hKey q.1 hq)
  normal_upper := fun q hq => L.normal_upper (key q.1, q.2) (hKey q.1 hq)
  transverse_width := fun q hq => L.transverse_width (key q.1, q.2) (hKey q.1 hq)
  transverse_phase := fun q hq => L.transverse_phase (key q.1, q.2) (hKey q.1 hq)
  transverse_margin := fun q hq => L.transverse_margin (key q.1, q.2) (hKey q.1 hq)
  clears_obstacles := fun q hq => L.clears_obstacles (key q.1, q.2) (hKey q.1 hq)
  separated := by
    intro p hp q hq hpq
    apply L.separated (Finset.mem_product.mpr ⟨hKey _ (Finset.mem_product.mp hp).1, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hKey _ (Finset.mem_product.mp hq).1, Finset.mem_univ _⟩)
    intro h
    exact hpq (Prod.ext (key.injective (congrArg Prod.fst h)) (congrArg (fun x : ι × Fin 3 => x.2) h))





end ContinuousRectangleTilings.PreselectedTransverseLanes


