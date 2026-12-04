-- Prove2me | Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
-- name    : RectangleTilingsCompactPacketReduction
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:22:25.835567+00:00
-- url     : https://prove2.me/theorems/ebfc2949-46c1-503a-bcd8-7b5aff60aa33
-- title:
--   RectangleTilingsCompactPacketReduction

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Orthants at the literal junction in the owner chart. -/
def InOrthantAt {d : ℕ} (center : Site d) (σ : Fin d → Bool) (u : Site d) : Prop :=
  InCoordinateOrthant σ (u - center)

def orthantChargeAt {d : ℕ} (P : Finset (Box d)) (center : Site d)
    (U : Finset (Site d)) (σ : Fin d → Bool) : RectangleChargeRing P := by
  classical
  exact finiteRegionCharge P (U.filter (InOrthantAt center σ))

@[simp]
theorem orthantChargeAt_zero {d : ℕ} (P : Finset (Box d))
    (U : Finset (Site d)) (σ : Fin d → Bool) :
    orthantChargeAt P 0 U σ = orthantFragmentCharge P U σ := by
  classical
  simp [orthantChargeAt, InOrthantAt, orthantFragmentCharge]





namespace HalfOpenLatticeBox

/-- A strict crossing has lattice cells on both sides of the cut at zero. -/
def CrossesZero {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  B.lower i < 0 ∧ 0 < B.upper i

instance {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) : Decidable (B.CrossesZero i) :=
  inferInstanceAs (Decidable (B.lower i < 0 ∧ 0 < B.upper i))

/-- Every missed cut keeps the outer box on the same side as the inner box. -/
def GuardsMissedCuts {d : ℕ} (C W : HalfOpenLatticeBox d) : Prop :=
  ∀ i, (0 ≤ C.lower i → 0 ≤ W.lower i) ∧ (C.upper i ≤ 0 → W.upper i ≤ 0)





end HalfOpenLatticeBox

 def guardedOrthantBox {d : ℕ} (C W : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    HalfOpenLatticeBox d :=
  ⟨fun i => if C.CrossesZero i ∧ σ i then 0 else W.lower i,
   fun i => if C.CrossesZero i ∧ ¬ σ i then 0 else W.upper i⟩















 structure GuardedIntervalMesh (M : ℕ) (a g s t : ℤ) where
  lo : ℤ
  hi : ℤ
  f : ℤ → ℤ
  ordered : lo < hi
  bounded : -(g + (M : ℤ)) < lo ∧ hi < g + (M : ℤ)
  width : g ≤ hi - lo
  residues : Int.ModEq (M : ℤ) (hi - lo) (t - s)
  left_eq : f lo = s
  right_eq : f hi = t
  admissible : AdmissibleChargeMesh M f
  mono : StrictMono f
  increment : ∀ k, a ≤ f (k + 1) - f k
  positive : 0 ≤ s → lo = 0 ∧ f 0 = s
  negative : t ≤ 0 → hi = 0 ∧ f 0 = t
  crosses : s < 0 → 0 < t → lo < 0 ∧ 0 < hi ∧ f 0 = 0
  left_collar : ∀ k ≤ lo, (0 ≤ s → lo ≤ k) → s - f k = a * (lo - k)
  right_collar : ∀ k ≥ hi, (t ≤ 0 → k ≤ hi) → f k - t = a * (k - hi)









/-- A fat original-grid rectangle in coordinates centred at a junction. -/
def IsFatCompactGrid {P : Finset (Box 4)} (a : ℤ) (R : ↥P) (B : HalfOpenLatticeBox 4) : Prop :=
  ∀ i, a ≤ B.upper i - B.lower i ∧ ((R.val i : ℤ) ∣ B.upper i - B.lower i) ∧
    (B.lower i ≠ 0 → a ≤ |B.lower i|) ∧ (B.upper i ≠ 0 → a ≤ |B.upper i|)















/-- The common physical work box enclosing all carriers of one compact packet. -/
def compactPacketWorkBox {d : ℕ} (C : HalfOpenLatticeBox d) (collar : ℤ) :
    HalfOpenLatticeBox d :=
  ⟨fun i => C.lower i - collar, fun i => C.upper i + collar⟩



end ContinuousRectangleTilings


