-- Prove2me | Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
-- name    : RectangleTilingsCommonAtlasCuts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:53:51.415574+00:00
-- url     : https://prove2.me/theorems/f74ca576-18eb-5ee8-8aed-536cea44642c
-- title:
--   RectangleTilingsCommonAtlasCuts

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart

/-! Keep the ordinary coarse grid and admit compatible physical wall insets. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure CommonAtlasCuts (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ) where
  allowed : Fin 3 → ℤ → Prop
  regular : ∀ j x, IsCoarseAtlasCut B phase mesh fat j x → allowed j x
  gap : ∀ j x y, allowed j x → allowed j y → x < y → (fat : ℤ) ≤ y - x

namespace CommonAtlasCuts



def withWallPhases {B : HalfOpenLatticeBox 3} {phase : Site 3} {period mesh fat reach : ℕ}
    (A : WallPhaseAtlas B phase mesh period fat reach) (hFat : fat ≤ mesh) :
    CommonAtlasCuts B phase mesh fat :=
  ⟨A.Cut, fun _ _ => Or.inl, A.cut_gap hFat⟩



end CommonAtlasCuts

/-- A choice of common gapped cuts certifies all stationary boxes. All
native rooms and regular leads may continue using their old coarse cuts. -/
def StationaryAtlasCuts {ι : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat : ℕ)
    (stationary : ι → HalfOpenLatticeBox 3) : Prop :=
  ∃ A : CommonAtlasCuts B phase mesh fat, ∀ p j,
    A.allowed j ((stationary p).lower j) ∧ A.allowed j ((stationary p).upper j)



theorem StationaryAtlasCuts.of_wall_phases {ι : Type} {B : HalfOpenLatticeBox 3} {phase : Site 3}
    {mesh period fat reach : ℕ} {stationary : ι → HalfOpenLatticeBox 3}
    (A : WallPhaseAtlas B phase mesh period fat reach) (hFat : fat ≤ mesh)
    (h : ∀ p j, A.Cut j ((stationary p).lower j) ∧ A.Cut j ((stationary p).upper j)) :
    StationaryAtlasCuts B phase mesh fat stationary :=
  ⟨CommonAtlasCuts.withWallPhases A hFat, h⟩

end ContinuousRectangleTilings


