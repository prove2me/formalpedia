-- Prove2me | Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
-- name    : RectangleTilingsLiteralCohortTags
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:59:41.641756+00:00
-- url     : https://prove2.me/theorems/c7588f0c-50f0-510e-9122-541c9e10df4c
-- title:
--   RectangleTilingsLiteralCohortTags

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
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
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_ec.hex_e7.Def_RectangleTilingsCompiledStackedCohort

/-! Exact finite grouping of physical endpoint slots in a periodic band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

variable {ι : Type}

def height (level : ι → ℤ) (len : ι → ℕ) (t : ι × Bool) : ℤ :=
  if t.2 then level t.1 + (len t.1 : ℤ) else level t.1

def tags (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ) : Finset (ι × Bool) := by
  classical
  exact (S.product Finset.univ).filter fun t => 0 < len t.1 ∧ start < height level len t ∧ height level len t < top

theorem mem_tags {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ} {t : ι × Bool} :
    t ∈ tags S level len start top ↔ t.1 ∈ S ∧ 0 < len t.1 ∧
      start < height level len t ∧ height level len t < top := by
  classical
  simp [tags]

theorem card_tags_le (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ) :
    (tags S level len start top).card ≤ 2 * S.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp [mul_comm])

variable (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)

abbrev Slot := ↥(tags S level len start top)

def cuts : Finset ℤ := (tags S level len start top).image (height level len)

abbrev Cut := ↥(cuts S level len start top)

def groups (z : Cut S level len start top) : Finset (Slot S level len start top) :=
  Finset.univ.filter fun t => height level len t.val = z.val

theorem mem_groups {z : Cut S level len start top} {t : Slot S level len start top} :
    t ∈ groups S level len start top z ↔ height level len t.val = z.val := by
  simp [groups]

def port (t : Slot S level len start top) : ι := t.val.1

def axis (t : Slot S level len start top) : Fin 3 := if t.val.2 then 0 else 1

theorem axis_ne_vertical (t : Slot S level len start top) : axis S level len start top t ≠ 2 := by
  unfold axis
  split <;> decide









theorem cut_inside (z : Cut S level len start top) : start < z.val ∧ z.val < top := by
  obtain ⟨t, ht, h⟩ := Finset.mem_image.mp z.property
  have hu := mem_tags.mp ht
  exact h ▸ hu.2.2

theorem axis_ne_of_same_port (t u : Slot S level len start top) (h : t ≠ u)
    (he : port S level len start top t = port S level len start top u) :
    axis S level len start top t ≠ axis S level len start top u := by
  intro ha
  apply h
  apply Subtype.ext
  apply Prod.ext he
  unfold axis at ha
  cases ht : t.val.2 <;> cases hu : u.val.2 <;> simp_all



/-- The groups retain precisely the positive-length physical endpoints
at their literal height, with no additional members. -/
def physicalSlotsEquiv (z : Cut S level len start top) :
    PhysicalEndpointCohort.Slot S level len z.val ≃ ↥(groups S level len start top z) := by
  classical
  have hIn := cut_inside S level len start top z
  let mk (t : PhysicalEndpointCohort.Slot S level len z.val) : ι × Bool :=
    (PhysicalEndpointCohort.port t, match t with | .inl _ => true | .inr _ => false)
  have hMem (t : PhysicalEndpointCohort.Slot S level len z.val) :
      (mk t).1 ∈ S ∧ 0 < len (mk t).1 ∧ height level len (mk t) = z.val := by
    cases t with
    | inl t =>
      have h := Finset.mem_filter.mp t.property
      exact ⟨h.1, h.2.2, by simpa [mk, PhysicalEndpointCohort.port, height] using h.2.1⟩
    | inr t =>
      have h := Finset.mem_filter.mp t.property
      exact ⟨h.1, h.2.2, by simpa [mk, PhysicalEndpointCohort.port, height] using h.2.1⟩
  let lift (t : PhysicalEndpointCohort.Slot S level len z.val) : Slot S level len start top :=
    ⟨mk t, mem_tags.mpr ⟨(hMem t).1, (hMem t).2.1, by rw [(hMem t).2.2]; exact hIn⟩⟩
  let view (t : PhysicalEndpointCohort.Slot S level len z.val) : ↥(groups S level len start top z) :=
    ⟨lift t, (mem_groups S level len start top).mpr (hMem t).2.2⟩
  apply Equiv.ofBijective view
  constructor
  · intro t u he
    apply PhysicalEndpointCohort.port_injective
    exact congrArg (fun v : ↥(groups S level len start top z) => v.val.val.1) he
  · intro t
    have h := mem_tags.mp t.val.property
    have hz := (mem_groups S level len start top).mp t.property
    by_cases ht : t.val.val.2 = true
    · have hE : t.val.val.1 ∈ PhysicalEndpointCohort.endings S level len z.val :=
        Finset.mem_filter.mpr ⟨h.1, by simpa [height, ht] using hz, h.2.1⟩
      refine ⟨Sum.inl ⟨t.val.val.1, hE⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact Prod.ext rfl ht.symm
    · have hFalse : t.val.val.2 = false := Bool.eq_false_of_not_eq_true ht
      have hS : t.val.val.1 ∈ PhysicalEndpointCohort.starts S level len z.val :=
        Finset.mem_filter.mpr ⟨h.1, by simpa [height, hFalse] using hz, h.2.1⟩
      refine ⟨Sum.inr ⟨t.val.val.1, hS⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact Prod.ext rfl hFalse.symm

@[simp] theorem physicalSlotsEquiv_port (z : Cut S level len start top)
    (t : PhysicalEndpointCohort.Slot S level len z.val) :
    port S level len start top ((physicalSlotsEquiv S level len start top z) t).val = PhysicalEndpointCohort.port t :=
  rfl

@[simp] theorem physicalSlotsEquiv_axis (z : Cut S level len start top)
    (t : PhysicalEndpointCohort.Slot S level len z.val) :
    axis S level len start top ((physicalSlotsEquiv S level len start top z) t).val = PhysicalEndpointCohort.axis t := by
  cases t <;> rfl



end ContinuousRectangleTilings.LiteralCohortTags


