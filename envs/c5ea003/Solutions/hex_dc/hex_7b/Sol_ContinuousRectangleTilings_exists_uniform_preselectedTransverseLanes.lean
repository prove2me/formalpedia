-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_uniform_preselectedTransverseLanes
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:04:05.55543+00:00
-- url     : https://prove2.me/submissions/3a29174f-f5ad-4c1a-854a-4f8e4f6c9a56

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_63.hex_22.Thm_ContinuousRectangleTilings_exists_transverse_periodicStreamParking_family

/-! Select every possible source lane before source clips or normal spans exist. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



/-- The width threshold depends on counts and short side bounds, never on
any actual source position, residue, movie width, or normal endpoints. -/
theorem exists_uniform_preselectedTransverseLanes_p2mProof_3e21aa5aebcb (mesh : ℕ+)
    (sourceCount obstacleCount side bound gap margin : ℕ) (hSide : (mesh : ℕ) ∣ side) :
    ∃ L : ℕ, 0 < L ∧
    ∀ {ι κ : Type} (ambient : HalfOpenLatticeBox 3) (phase : Site 3) (I : Finset ι) (J : Finset κ)
      (obstacle : κ → HalfOpenLatticeBox 3),
    I.card ≤ sourceCount → J.card ≤ obstacleCount →
    (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
      (obstacle q).upper j - (obstacle q).lower j ≤ (bound : ℤ)) →
    (∀ j, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
    Nonempty (PreselectedTransverseLanes mesh phase ambient I J obstacle side gap margin) := by
  let pitch := side + (mesh : ℕ) + max bound side + 2 * gap
  let L := (obstacleCount + 3 * sourceCount + 1) * pitch + 2 * margin + 1
  refine ⟨L, by dsimp only [L]; omega, ?_⟩
  intro ι κ ambient phase I J obstacle hI hJ hSmall hAmbient
  let keys : Finset (ι × Fin 3) := I.product Finset.univ
  let anchor (j : Fin 3) := residueLaneStart (mesh : ℕ) (ambient.lower j) 0 (phase j) 0
  have hAnchor (j : Fin 3) : ambient.lower j ≤ anchor j ∧
      anchor j < ambient.lower j + (mesh : ℤ) ∧ anchor j ≡ phase j [ZMOD (mesh : ℤ)] := by
    simpa only [anchor, Nat.cast_zero, zero_mul, add_zero] using
      residueLaneStart_spec (mesh : ℕ) mesh.pos (ambient.lower j) 0 (phase j) 0
  let dummy (p : ι × Fin 3) : HalfOpenLatticeBox 3 :=
    ⟨(fun j => if j = p.2 then ambient.lower j else anchor j),
      fun j => if j = p.2 then ambient.upper j else anchor j + (side : ℤ)⟩
  have hBudget : side + (mesh : ℕ) ≤ L := by
    have hp : side + (mesh : ℕ) ≤ pitch := by dsimp only [pitch]; omega
    have hn : pitch ≤ (obstacleCount + 3 * sourceCount + 1) * pitch :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [L]
    omega
  have hOrder (j : Fin 3) : ambient.lower j ≤ ambient.upper j := by
    have h := hAmbient j
    have hn := Int.natCast_nonneg L
    omega
  have hDummyNest (p : ι × Fin 3) : (dummy p).IsNestedIn ambient := by
    intro j
    change ambient.lower j ≤ (if j = p.2 then ambient.lower j else anchor j) ∧
      (if j = p.2 then ambient.lower j else anchor j) ≤
        (if j = p.2 then ambient.upper j else anchor j + (side : ℤ)) ∧
      (if j = p.2 then ambient.upper j else anchor j + (side : ℤ)) ≤ ambient.upper j
    have hh : ((side + (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper j - ambient.lower j :=
      (Int.ofNat_le.mpr hBudget).trans (hAmbient j)
    have ha := hAnchor j
    have ho := hOrder j
    have hn := Int.natCast_nonneg side
    push_cast at hh
    split_ifs <;> exact ⟨by omega, by omega, by omega⟩
  have hDummyWidth (p : ι × Fin 3) (j : Fin 3) (hj : j ≠ p.2) :
      (dummy p).upper j - (dummy p).lower j ≤ (side : ℤ) := by
    simp only [dummy, if_neg hj, add_sub_cancel_left, le_refl]
  have hRoom (j : Fin 3) :
      ((((J.card + keys.card + 1) * (side + (mesh : ℕ) + max bound side + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        ambient.upper j - ambient.lower j := by
    have hk : keys.card ≤ 3 * sourceCount := by
      have hk0 : keys.card = I.card * 3 := by simp [keys]
      rw [hk0]
      omega
    have hMul := Nat.mul_le_mul_right pitch (show J.card + keys.card + 1 ≤ obstacleCount + 3 * sourceCount + 1 by omega)
    have hb : (J.card + keys.card + 1) * pitch + 2 * margin ≤ L := by dsimp only [L]; omega
    exact (Int.ofNat_le.mpr hb).trans (hAmbient j)
  obtain ⟨shift, hData, hPair⟩ := exists_transverse_periodicStreamParking_family ambient mesh keys dummy Prod.snd
    J obstacle bound side gap margin (fun p _ => hDummyNest p) (fun p _ => hDummyWidth p) hSmall hRoom
  let box (p : ι × Fin 3) := (dummy p).translate (shift p)
  have hKey (p : ι × Fin 3) (hp : p.1 ∈ I) : p ∈ keys :=
    Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩
  refine ⟨{
    box := box
    nested := fun p hp => (hData p (hKey p hp)).2.2.1
    normal_lower := ?_
    normal_upper := ?_
    transverse_width := ?_
    transverse_phase := ?_
    transverse_margin := fun p hp => (hData p (hKey p hp)).2.2.2.1
    clears_obstacles := fun p hp => (hData p (hKey p hp)).2.2.2.2
    separated := hPair }⟩
  · intro p hp
    have hn := (hData p (hKey p hp)).1
    change shift p p.2 + (if p.2 = p.2 then ambient.lower p.2 else _) = ambient.lower p.2
    simp only [if_true, hn, zero_add]
  · intro p hp
    have hn := (hData p (hKey p hp)).1
    change shift p p.2 + (if p.2 = p.2 then ambient.upper p.2 else _) = ambient.upper p.2
    simp only [if_true, hn, zero_add]
  · intro p hp j hj
    change shift p j + (if j = p.2 then ambient.upper j else anchor j + (side : ℤ)) -
      (shift p j + (if j = p.2 then ambient.lower j else anchor j)) = _
    simp only [if_neg hj]
    ring
  · intro p hp j hj
    have hs : shift p j ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr ((hData p (hKey p hp)).2.1 j)
    have hw : (side : ℤ) ≡ 0 [ZMOD (mesh : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hSide)
    have hl := hs.add (hAnchor j).2.2
    have hu := hl.add hw
    constructor
    · simpa only [box, HalfOpenLatticeBox.translate, Pi.add_apply, dummy, if_neg hj, zero_add] using hl
    · simpa only [box, HalfOpenLatticeBox.translate, Pi.add_apply, dummy, if_neg hj, zero_add, add_zero,
        add_assoc] using hu

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_uniform_preselectedTransverseLanes_p2mProof_3e21aa5aebcb := @ContinuousRectangleTilings.exists_uniform_preselectedTransverseLanes_p2mProof_3e21aa5aebcb
