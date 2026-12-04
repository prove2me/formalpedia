-- Prove2me | Definitions.hex_78.hex_02.Def_RectangleTilingsTerminalCornerPatch
-- name    : RectangleTilingsTerminalCornerPatch
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:02.059985+00:00
-- url     : https://prove2.me/theorems/7802099d-b0e7-51bf-9f56-2151aae2c572
-- title:
--   RectangleTilingsTerminalCornerPatch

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! A terminal residue patch separated from the projections of every carrier. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def cornerPatchWidth (N M a minimum D gap : ℕ) : ℕ :=
  max (2 * (M * (minimum + 1)) + a * M)
    (2 * minimum + endpointAvoidanceWidth N M (D + a * M + gap) + a * M)

/-- Move the residue patch in both coordinates so every physical
carrier belongs to a corner rectangle. Carrier contacts with the
ambient boundary are unrestricted. -/
theorem exists_terminalCornerResiduePatch {ι : Type*}
    (B : HalfOpenLatticeBox 2) (I : Finset ι) (carrier : ι → HalfOpenLatticeBox 2)
    (N M a minimum D gap : ℕ) (hN : I.card ≤ N) (hM : 0 < M) (ha : minimum ≤ a)
    (hphase : (a : ℤ) ≡ 1 [ZMOD (M : ℤ)])
    (hSize : ∀ t ∈ I, ∀ j, (carrier t).upper j - (carrier t).lower j ≤ (D : ℤ))
    (hBox : ∀ j, (cornerPatchWidth N M a minimum D gap : ℤ) ≤ B.upper j - B.lower j) :
    ∃ Q : HalfOpenLatticeBox 2, Q.IsNestedIn B ∧
      (∀ j, ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ Q.upper j - Q.lower j = ((a * n : ℕ) : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ Q.upper j - Q.lower j) ∧
      (∀ j, (minimum : ℤ) ≤ Q.lower j - B.lower j ∧ (M : ℤ) ∣ Q.lower j - B.lower j) ∧
      (∀ j, (minimum : ℤ) ≤ B.upper j - Q.upper j ∧ (M : ℤ) ∣ B.upper j - Q.upper j) ∧
      (∀ t ∈ I, ∀ j, (carrier t).upper j + (gap : ℤ) ≤ Q.lower j ∨
        Q.upper j + (gap : ℤ) ≤ (carrier t).lower j) := by
  classical
  have hBase (j : Fin 2) :
      (((2 * (M * (minimum + 1)) + a * M : ℕ)) : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hBox j)
  obtain ⟨old, _, hCounts, hThick, hLeft, hRight⟩ :=
    exists_terminalCap_residuePatch B M a minimum hM ha hphase hBase
  let width (j : Fin 2) := old.upper j - old.lower j
  let radius := D + a * M + gap
  let levels (j : Fin 2) := I.image (fun t => (carrier t).lower j)
  have hcard (j : Fin 2) : (levels j).card ≤ N := Finset.card_image_le.trans hN
  have hadmit (j : Fin 2) := exists_residueCorrect_avoiding_endpoints (levels j) N M radius
    (B.lower j + (minimum : ℤ)) (B.lower j) (hcard j) hM
  choose anchor hlo hhi hmod hfar using hadmit
  let Q : HalfOpenLatticeBox 2 := ⟨anchor, fun j => anchor j + width j⟩
  have hWidth (j : Fin 2) : Q.upper j - Q.lower j = width j := by
    change anchor j + width j - anchor j = width j
    omega
  have hLen (j : Fin 2) : width j ≤ ((a * M : ℕ) : ℤ) := by
    obtain ⟨n, _, hn, h⟩ := hCounts j
    change width j = _ at h
    rw [h]
    exact_mod_cast Nat.mul_le_mul_left a hn
  have hleft (j : Fin 2) : (minimum : ℤ) ≤ Q.lower j - B.lower j ∧
      (M : ℤ) ∣ Q.lower j - B.lower j := by
    change (minimum : ℤ) ≤ anchor j - B.lower j ∧ (M : ℤ) ∣ anchor j - B.lower j
    exact ⟨by have := hlo j; omega, (hmod j).symm.dvd⟩
  have hright (j : Fin 2) : (minimum : ℤ) ≤ B.upper j - Q.upper j ∧
      (M : ℤ) ∣ B.upper j - Q.upper j := by
    constructor
    · have hw : ((2 * minimum + endpointAvoidanceWidth N M radius + a * M : ℕ) : ℤ) ≤
          B.upper j - B.lower j := (Int.ofNat_le.mpr (le_max_right _ _)).trans (hBox j)
      simp only [Nat.cast_add, Nat.cast_mul] at hw
      have hLen' := hLen j
      rw [Nat.cast_mul] at hLen'
      have hh := hhi j
      change (minimum : ℤ) ≤ B.upper j - (anchor j + width j)
      omega
    · have he : B.upper j - Q.upper j =
          (B.upper j - old.upper j) + (old.lower j - B.lower j) - (Q.lower j - B.lower j) := by
        change B.upper j - (anchor j + (old.upper j - old.lower j)) = _
        change _ = _ - (anchor j - B.lower j)
        omega
      rw [he]
      exact dvd_sub (dvd_add (hRight j).2 (hLeft j).2) (hleft j).2
  refine ⟨Q, ?_, fun j => by rw [hWidth]; exact hCounts j,
    (fun j => by rw [hWidth]; exact hThick j), hleft, hright, ?_⟩
  · intro j
    have hl := (hleft j).1
    have hr := (hright j).1
    have hm : (minimum : ℤ) ≤ width j := hThick j
    have h := hWidth j
    omega
  · intro t ht j
    have hf := hfar j ((carrier t).lower j) (Finset.mem_image_of_mem _ ht)
    have hs := hSize t ht j
    have hh := hWidth j
    have hw := hLen j
    have hAM : (0 : ℤ) ≤ (a : ℤ) * (M : ℤ) := by positivity
    change (radius : ℤ) < |anchor j - (carrier t).lower j| at hf
    change _ ≤ anchor j ∨ anchor j + width j + (gap : ℤ) ≤ _
    rcases le_or_gt ((carrier t).lower j) (anchor j) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hf
      dsimp [radius] at hf
      push_cast at hf hw
      exact Or.inl (by omega)
    · rw [abs_of_neg (sub_neg.mpr h)] at hf
      dsimp [radius] at hf
      push_cast at hf hw
      exact Or.inr (by omega)

end ContinuousRectangleTilings


