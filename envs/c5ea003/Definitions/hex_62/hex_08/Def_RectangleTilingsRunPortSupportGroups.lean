-- Prove2me | Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
-- name    : RectangleTilingsRunPortSupportGroups
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:24.751482+00:00
-- url     : https://prove2.me/theorems/62085f2a-b5e2-5a70-a1e3-32bd203773cc
-- title:
--   RectangleTilingsRunPortSupportGroups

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Fragments of one run fall into one or two groups. Members of a
group keep the same literal normal interval. Split groups use two
separated transverse windows. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure RunPortSupportGroups {n : ℕ} (port : Fin n → HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (guard : ℕ) where
  side : Fin n → Bool
  common : ∀ p q, side p = side q →
    (port p).lower normal = (port q).lower normal ∧
    (port p).upper normal = (port q).upper normal
  tangent : Fin 4
  tangent_ne_normal : tangent ≠ normal
  tangent_ne_movie : tangent ≠ movie
  separate : ∀ p q, side p = false → side q = true →
    (port p).upper tangent + (guard : ℤ) ≤ (port q).lower tangent

namespace RunPortSupportGroups

def HasBoundedFootprints {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard : ℕ} (S : RunPortSupportGroups port movie normal guard) (bound : ℕ) : Prop :=
  ∀ p q, S.side p = S.side q → ∀ j ≠ normal, j ≠ movie →
    (port p).upper j - (port q).lower j ≤ (bound : ℤ)

theorem HasBoundedFootprints.weaken {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard bound bound' : ℕ} {S : RunPortSupportGroups port movie normal guard}
    (h : S.HasBoundedFootprints bound) (hle : bound ≤ bound') : S.HasBoundedFootprints bound' :=
  fun p q hs j hn hm => (h p q hs j hn hm).trans (Int.ofNat_le.mpr hle)

def of_common {n : ℕ} (port : Fin n → HalfOpenLatticeBox 4) (movie normal : Fin 4) (guard : ℕ)
    (a b : ℤ) (h : ∀ p, (port p).lower normal = a ∧ (port p).upper normal = b) :
    RunPortSupportGroups port movie normal guard := by
  have hAxes : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
  let tangent := (hAxes normal movie).choose
  exact ⟨fun _ => false, fun p q _ => ⟨(h p).1.trans (h q).1.symm, (h p).2.trans (h q).2.symm⟩,
    tangent, (hAxes normal movie).choose_spec.1, (hAxes normal movie).choose_spec.2,
    fun _ _ _ h => Bool.noConfusion h⟩

def of_split {n left right : ℕ} (port : Fin n → HalfOpenLatticeBox 4)
    (movie normal tangent : Fin 4) (guard : ℕ) (hN : tangent ≠ normal) (hM : tangent ≠ movie)
    (L : Fin left → HalfOpenLatticeBox 4) (R : Fin right → HalfOpenLatticeBox 4)
    (e : Fin n ≃ Fin left ⊕ Fin right)
    (hPort : ∀ p, port p = Sum.elim L R (e p))
    (a cut b : ℤ)
    (hL : ∀ p, (L p).lower normal = a ∧ (L p).upper normal = cut)
    (hR : ∀ p, (R p).lower normal = cut ∧ (R p).upper normal = b)
    (hGuard : ∀ l r, (L l).upper tangent + (guard : ℤ) ≤ (R r).lower tangent) :
    RunPortSupportGroups port movie normal guard where
  side := fun p => Sum.elim (fun _ => false) (fun _ => true) (e p)
  common := by
    intro p q
    rw [hPort p, hPort q]
    rcases e p with p | p <;> rcases e q with q | q
    · intro _
      exact ⟨(hL p).1.trans (hL q).1.symm, (hL p).2.trans (hL q).2.symm⟩
    · intro h
      cases h
    · intro h
      cases h
    · intro _
      exact ⟨(hR p).1.trans (hR q).1.symm, (hR p).2.trans (hR q).2.symm⟩
  tangent := tangent
  tangent_ne_normal := hN
  tangent_ne_movie := hM
  separate := by
    intro p q
    rw [hPort p, hPort q]
    rcases e p with p | p <;> rcases e q with q | q
    · intro _ h
      exact Bool.noConfusion h
    · intro _ _
      exact hGuard p q
    · intro h _
      exact Bool.noConfusion h
    · intro h _
      exact Bool.noConfusion h

def reflectMovie {n : ℕ} {port : Fin n → HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {guard : ℕ} (S : RunPortSupportGroups port movie normal guard)
    (h : normal ≠ movie) (c : ℤ) :
    RunPortSupportGroups (fun p => (port p).reflect movie c) movie normal guard where
  side := S.side
  common := by
    intro p q he
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne h] using S.common p q he
  tangent := S.tangent
  tangent_ne_normal := S.tangent_ne_normal
  tangent_ne_movie := S.tangent_ne_movie
  separate := by
    intro p q hp hq
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne S.tangent_ne_movie] using S.separate p q hp hq



end RunPortSupportGroups
end ContinuousRectangleTilings


