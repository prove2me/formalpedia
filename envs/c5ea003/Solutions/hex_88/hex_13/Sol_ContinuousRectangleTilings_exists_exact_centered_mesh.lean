-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_exact_centered_mesh
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:37:43.028813+00:00
-- url     : https://prove2.me/submissions/b290b352-9625-4c91-aca7-1d4e184729a1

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



private theorem centeredMesh_increment (a leftExtra rightExtra t : ℤ) :
    centeredMesh a leftExtra rightExtra (t + 1) - centeredMesh a leftExtra rightExtra t =
      if t = -1 then a + leftExtra else if t = 0 then a + rightExtra else a := by
  by_cases hleft : t < -1
  · have h₁ : t < 0 := by omega
    have h₂ : t + 1 < 0 := by omega
    have h₃ : ¬ 0 < t := by omega
    have h₄ : ¬ 0 < t + 1 := by omega
    have h₅ : t ≠ -1 := by omega
    have h₆ : t ≠ 0 := by omega
    simp only [centeredMesh, h₁, h₂, h₃, h₄, h₅, h₆, if_true, if_false]
    ring
  by_cases he : t = -1
  · subst t
    norm_num [centeredMesh, add_comm]
  by_cases hz : t = 0
  · subst t
    norm_num [centeredMesh]
  · have h₁ : 0 < t := by omega
    have h₂ : 0 < t + 1 := by omega
    have h₃ : ¬ t < 0 := by omega
    have h₄ : ¬ t + 1 < 0 := by omega
    simp only [centeredMesh, he, hz, h₁, h₂, h₃, h₄, if_true, if_false]
    ring

/-- Expand the two depths of an interval about the cut zero exactly.
For a zero compressed depth the corresponding target depth is also zero. -/
theorem exists_exact_centered_mesh_p2mProof_ac4773bcaddd (M : ℕ) (a l r L R : ℤ)
    (ha : 0 < a) (hmod : Int.ModEq (M : ℤ) a 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hlL : a * l ≤ L) (hrR : a * r ≤ R)
    (hlres : Int.ModEq (M : ℤ) l L) (hrres : Int.ModEq (M : ℤ) r R)
    (hlzero : l = 0 → L = 0) (hrzero : r = 0 → R = 0) :
    ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
      (∀ t, a ≤ φ (t + 1) - φ t) ∧
      φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
      (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
      (∀ t ≥ r, φ t - φ r = a * (t - r)) := by
  let eL := L - a * l
  let eR := R - a * r
  let φ := centeredMesh a eL eR
  have hLnon : 0 ≤ eL := sub_nonneg.mpr hlL
  have hRnon : 0 ≤ eR := sub_nonneg.mpr hrR
  have hLdiv : (M : ℤ) ∣ eL := by
    have h : Int.ModEq (M : ℤ) (a * l) l := by
      simpa only [one_mul] using hmod.mul (Int.ModEq.refl l)
    exact (h.trans hlres).dvd
  have hRdiv : (M : ℤ) ∣ eR := by
    have h : Int.ModEq (M : ℤ) (a * r) r := by
      simpa only [one_mul] using hmod.mul (Int.ModEq.refl r)
    exact (h.trans hrres).dvd
  have h0L : l = 0 → eL = 0 := by
    intro h
    simp [eL, h, hlzero h]
  have h0R : r = 0 → eR = 0 := by
    intro h
    simp [eR, h, hrzero h]
  have hwidth (t : ℤ) : a ≤ φ (t + 1) - φ t := by
    rw [centeredMesh_increment]
    split_ifs <;> omega
  have hadmissible : AdmissibleChargeMesh M φ := by
    intro t
    rw [centeredMesh_increment]
    split_ifs
    · simpa only [add_zero] using hmod.add (Int.modEq_zero_iff_dvd.mpr hLdiv)
    · simpa only [add_zero] using hmod.add (Int.modEq_zero_iff_dvd.mpr hRdiv)
    · exact hmod
  have hmono : StrictMono φ := strictMono_int_of_lt_succ fun t =>
    sub_pos.mp (ha.trans_le (hwidth t))
  have hφzero : φ 0 = 0 := by simp [φ, centeredMesh]
  have hleft (t : ℤ) (ht : t ≤ -l) : φ t = a * t - eL := by
    have hnp : ¬ 0 < t := by omega
    by_cases hn : t < 0
    · simp [φ, centeredMesh, hnp, hn]
    · have h : l = 0 := by omega
      simp [φ, centeredMesh, hnp, hn, h0L h]
  have hright (t : ℤ) (ht : r ≤ t) : φ t = a * t + eR := by
    have hnn : ¬ t < 0 := by omega
    by_cases hp : 0 < t
    · simp [φ, centeredMesh, hnn, hp]
    · have h : r = 0 := by omega
      simp [φ, centeredMesh, hnn, hp, h0R h]
  refine ⟨φ, hadmissible, hmono, hwidth, hφzero, ?_, ?_, ?_, ?_⟩
  · rw [hleft _ le_rfl]
    dsimp [eL]
    ring
  · rw [hright _ le_rfl]
    dsimp [eR]
    ring
  · intro t ht
    rw [hleft _ le_rfl, hleft _ ht]
    ring
  · intro t ht
    rw [hright _ ht, hright _ le_rfl]
    ring



















end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.exists_exact_centered_mesh_p2mProof_ac4773bcaddd := @ContinuousRectangleTilings.exists_exact_centered_mesh_p2mProof_ac4773bcaddd
