-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_transverse_periodicStreamParking
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:28:02.311085+00:00
-- url     : https://prove2.me/submissions/87086dfc-0628-4aba-91a7-b1b96ef8c92a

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
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_b2.hex_e8.Thm_ContinuousRectangleTilings_exists_clearRoom_of_bounded_side

/-! Actual residue-correct parking lanes for long streams. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings



/-- Park a long stream without changing either of its normal endpoints.
Every obstacle needs a bounded side in only one transverse direction.
The room budget is independent of the length of any normal support. -/
theorem exists_transverse_periodicStreamParking_p2mProof_5b53851f1744 {ι : Type*}
    (ambient source : HalfOpenLatticeBox 3) (normal : Fin 3) (M : ℕ+)
    (I : Finset ι) (H : ι → HalfOpenLatticeBox 3) (bound width gap margin : ℕ)
    (hSource : source.IsNestedIn ambient)
    (hWidth : ∀ j ≠ normal, source.upper j - source.lower j ≤ (width : ℤ))
    (hSmall : ∀ p ∈ I, ∃ j ≠ normal, (H p).upper j - (H p).lower j ≤ (bound : ℤ))
    (hClear : ∀ j ≠ normal, ((((I.card + 1) * (width + (M : ℕ) + bound + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
      ambient.upper j - ambient.lower j) :
    ∃ shift : Site 3,
      let parked := source.translate shift
      shift normal = 0 ∧ (∀ j, (M : ℤ) ∣ shift j) ∧
      parked.IsNestedIn ambient ∧
      (∀ j ≠ normal, ambient.lower j + (margin : ℤ) ≤ parked.lower j ∧
        parked.upper j + (margin : ℤ) ≤ ambient.upper j) ∧
      (∀ p ∈ I, parked.SeparatedBy (H p) (gap : ℤ)) := by
  let side := width + (M : ℕ)
  let base := parkingBase ambient normal
  let obs := fun p => parkingBase (H p) normal
  have hThin (p : ι) (hp : p ∈ I) : ∃ j, (obs p).upper j - (obs p).lower j ≤ (bound : ℤ) := by
    obtain ⟨j, hj, hh⟩ := hSmall p hp
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨k, hh⟩
  obtain ⟨R, hSide, hMargin, hAvoid⟩ := exists_clearRoom_of_bounded_side base I obs bound side gap margin hThin
    (fun j => hClear (normal.succAbove j) (Fin.succAbove_ne _ _))
  let anchor (j : Fin 2) := residueLaneStart (M : ℕ) (R.lower j) 0 (source.lower (normal.succAbove j)) 0
  have hAnchor (j : Fin 2) : R.lower j ≤ anchor j ∧ anchor j < R.lower j + (M : ℤ) ∧
      anchor j ≡ source.lower (normal.succAbove j) [ZMOD (M : ℤ)] := by
    simpa only [anchor, Nat.cast_zero, zero_mul, add_zero] using
      residueLaneStart_spec (M : ℕ) M.pos (R.lower j) 0 (source.lower (normal.succAbove j)) 0
  let shift := Fin.insertNth (α := fun _ : Fin 3 => ℤ) normal 0
    (fun j => anchor j - source.lower (normal.succAbove j))
  let parked := source.translate shift
  have hNorm : shift normal = 0 := Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℤ) _ _ _
  have hLo (j : Fin 2) : parked.lower (normal.succAbove j) = anchor j := by
    change shift (normal.succAbove j) + source.lower (normal.succAbove j) = anchor j
    simp only [shift, Fin.insertNth_apply_succAbove, sub_add_cancel]
  have hUp (j : Fin 2) : parked.upper (normal.succAbove j) =
      anchor j + (source.upper (normal.succAbove j) - source.lower (normal.succAbove j)) := by
    change shift (normal.succAbove j) + source.upper (normal.succAbove j) =
      anchor j + (source.upper (normal.succAbove j) - source.lower (normal.succAbove j))
    simp only [shift, Fin.insertNth_apply_succAbove]
    ring
  have hNested : (parkingBase parked normal).IsNestedIn R := by
    intro j
    change R.lower j ≤ parked.lower (normal.succAbove j) ∧
      parked.lower (normal.succAbove j) ≤ parked.upper (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) ≤ R.upper j
    have hSrc := (hSource (normal.succAbove j)).2.1
    have hW := hWidth (normal.succAbove j) (Fin.succAbove_ne _ _)
    have h := hAnchor j
    have hs := hSide j
    change R.upper j - R.lower j = ((width + (M : ℕ) : ℕ) : ℤ) at hs
    push_cast at hs
    rw [hLo j, hUp j]
    omega
  have hMargin' (j : Fin 2) : ambient.lower (normal.succAbove j) + (margin : ℤ) ≤ parked.lower (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) + (margin : ℤ) ≤ ambient.upper (normal.succAbove j) := by
    have hb := hMargin j
    have hn := hNested j
    change ambient.lower (normal.succAbove j) + (margin : ℤ) ≤ R.lower j ∧
      R.upper j + (margin : ℤ) ≤ ambient.upper (normal.succAbove j) at hb
    change R.lower j ≤ parked.lower (normal.succAbove j) ∧
      parked.lower (normal.succAbove j) ≤ parked.upper (normal.succAbove j) ∧
      parked.upper (normal.succAbove j) ≤ R.upper j at hn
    omega
  refine ⟨shift, hNorm, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      rw [hNorm]
      exact dvd_zero _
    · change (M : ℤ) ∣ shift (normal.succAbove k)
      rw [show shift (normal.succAbove k) =
        anchor k - source.lower (normal.succAbove k) from Fin.insertNth_apply_succAbove _ _ _ _]
      exact (hAnchor k).2.2.symm.dvd
  · intro j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove normal j
    · subst j
      change ambient.lower normal ≤ shift normal + source.lower normal ∧
        shift normal + source.lower normal ≤ shift normal + source.upper normal ∧
        shift normal + source.upper normal ≤ ambient.upper normal
      simpa only [hNorm, zero_add] using hSource normal
    · have h := hMargin' k
      have hv : parked.lower (normal.succAbove k) ≤ parked.upper (normal.succAbove k) := (hNested k).2.1
      have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
      exact ⟨(le_add_of_nonneg_right hm).trans h.1, hv, (le_add_of_nonneg_right hm).trans h.2⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hMargin' k
  · intro p hp
    obtain ⟨j, hj⟩ := hAvoid p hp
    have hn := hNested j
    refine ⟨normal.succAbove j, ?_⟩
    rcases hj with h | h
    · left
      have hUp : parked.upper (normal.succAbove j) ≤ R.upper j := hn.2.2
      change R.upper j + (gap : ℤ) ≤ (H p).lower (normal.succAbove j) at h
      change parked.upper (normal.succAbove j) + (gap : ℤ) ≤ (H p).lower (normal.succAbove j)
      omega
    · right
      have hLo : R.lower j ≤ parked.lower (normal.succAbove j) := hn.1
      exact h.trans hLo



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_transverse_periodicStreamParking_p2mProof_5b53851f1744 := @ContinuousRectangleTilings.exists_transverse_periodicStreamParking_p2mProof_5b53851f1744
