-- Prove2me | Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
-- name    : RectangleTilingsPositiveAnnulus
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:50.808689+00:00
-- url     : https://prove2.me/theorems/2647524b-074b-5645-ac95-d8982a718102
-- title:
--   RectangleTilingsPositiveAnnulus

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
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Positive phase annuli with bounded collars

Round up the carrier widths on its original tile grid. Round the two
outer endpoint distances up on the common phase grid, with clearance for
the normal-band filler. Both successive shells then tile positively.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- The least multiple of positive `M` at or above `x`. -/
def roundUpMultiple (M : ℕ) (x : ℤ) : ℤ := x + (-x) % (M : ℤ)

theorem roundUpMultiple_spec {M : ℕ} (hM : 0 < M) (x : ℤ) :
    (M : ℤ) ∣ roundUpMultiple M x ∧ x ≤ roundUpMultiple M x ∧
      roundUpMultiple M x < x + (M : ℤ) := by
  have hp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  unfold roundUpMultiple
  refine ⟨⟨-((-x) / (M : ℤ)), ?_⟩, ?_, ?_⟩
  · have h := Int.emod_add_mul_ediv (-x) (M : ℤ)
    rw [mul_neg]
    omega
  · have h := Int.emod_nonneg (-x) hp.ne'
    omega
  · have h := Int.emod_lt_of_pos (-x) hp
    omega



theorem HalfOpenLatticeBox.IsNestedIn.finsetCells_subset {d : ℕ}
    {inner outer : HalfOpenLatticeBox d} (h : inner.IsNestedIn outer) :
    inner.finsetCells ⊆ outer.finsetCells := by
  intro u hu
  apply (outer.mem_finsetCells_iff u).mpr
  intro i
  have hi := (inner.mem_finsetCells_iff u).mp hu i
  exact ⟨(h i).1.trans hi.1, hi.2.trans_le (h i).2.2⟩

theorem FiniteRegionTiling.union_shells {d : ℕ} {P : Finset (Box d)} {U V S : Finset (Site d)}
    (hSV : S ⊆ V) (hVU : V ⊆ U) (hUV : FiniteRegionTiling P (U \ V))
    (hVS : FiniteRegionTiling P (V \ S)) : FiniteRegionTiling P (U \ S) := by
  have hdisj : Disjoint (U \ V) (V \ S) := Finset.disjoint_left.mpr fun _ hu hv =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1
  have hcover : (U \ V) ∪ (V \ S) = U \ S := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : u ∈ V
    · simp [hv, hVU hv]
    · have hs : u ∉ S := fun hu => hv (hSV hu)
      simp [hv, hs]
  rw [← hcover]
  exact hUV.union hVS hdisj



/-- An orthant relative to the cut axes only, with the tangent uncut. -/
def InTangentOrthant {d : ℕ} (j : Fin d) (σ : {i : Fin d // i ≠ j} → Bool)
    (u : Site d) : Prop :=
  ∀ i : {i : Fin d // i ≠ j}, if σ i then 0 ≤ u i.val else u i.val < 0

instance {d : ℕ} (j : Fin d) (σ : {i : Fin d // i ≠ j} → Bool) :
    DecidablePred (InTangentOrthant j σ) := fun u =>
  inferInstanceAs (Decidable (∀ i : {i : Fin d // i ≠ j}, if σ i then 0 ≤ u i.val else u i.val < 0))



















end ContinuousRectangleTilings


