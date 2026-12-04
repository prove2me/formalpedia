-- Prove2me | Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages
-- name    : RectangleTilingsNeutralParticleStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:05:28.557944+00:00
-- url     : https://prove2.me/theorems/693bcedf-31f2-5c0c-82e3-78de0b322aeb
-- title:
--   RectangleTilingsNeutralParticleStages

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_2b.hex_5a.Def_RectangleTilingsTileReplacementStages
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_a2.hex_b0.Def_RectangleTilingsParticleStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Positive birth and death stages

Full rows and columns have a periodic transverse side. A phase-zero
particle has a positive periodic type.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open SparseDetourStages

/-- A neutral carrier with a periodic transverse side permits every
central type. A period-divisible type suffices for any thick carrier. -/
theorem exists_neutralBirthDeathStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base F : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (start : ℤ) (H height : ℕ),
      let obstacles := T.biUnion fun t => (stationary t).finsetCells
      StageGeometry C base T stationary F →
      (∀ i, (C : ℤ) ≤ F.upper i - F.lower i) →
      (M : ℕ) ∣ H → height ≤ H → C ≤ height → C ≤ H - height →
      ((M : ℕ) ∣ height ∨ ∃ i, ((M : ℕ) : ℤ) ∣ F.upper i - F.lower i) →
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H 0 (H - height)) ∧
      FiniteRegionTiling P (region base.finsetCells obstacles F.finsetCells F.finsetCells
        start H height 0) := by
  obtain ⟨CB, hCB, hbackground⟩ := exists_fixedFootprintStage_threshold hP M hM
  obtain ⟨CK, hblock⟩ := exists_periodicParticleBlock_threshold hP M hM
  let C := max CB CK
  have hBC : CB ≤ C := le_max_left _ _
  have hKC : CK ≤ C := le_max_right _ _
  refine ⟨C, hCB.trans_le hBC, ?_⟩
  intro ι base F T stationary start H height
  dsimp only
  intro hG hF hH hle hlow hhigh hneutral
  have hwB (i : Fin 2) : (CB : ℤ) ≤ F.upper i - F.lower i :=
    (Int.ofNat_le.mpr hBC).trans (hF i)
  have hwK (i : Fin 2) : (CK : ℤ) ≤ F.upper i - F.lower i :=
    (Int.ofNat_le.mpr hKC).trans (hF i)
  have hborn := hblock F start height hwK (hKC.trans hlow) hneutral
  have hdied := hblock F (start + (height : ℤ)) (H - height) hwK (hKC.trans hhigh)
    (hneutral.imp (fun hn => Nat.dvd_sub hH hn) id)
  refine ⟨hbackground base F T stationary start H 0 height (hG.mono hBC) hwB hH (Nat.zero_le _) hle ?_,
    ?_⟩
  · simpa using hborn
  · simpa using hbackground base F T stationary start H height H (hG.mono hBC) hwB hH hle le_rfl hdied

private def rowOffset (M : ℕ+) (axis : Fin 2) (k : Fin (M : ℕ)) : Offset (axisBar axis M) :=
  fun j => if h : j = axis then Fin.cast (by subst j; simp) k else ⟨0, (axisBar axis M j).pos⟩

private def rowOffsetEquiv (M : ℕ+) (axis : Fin 2) : Fin (M : ℕ) ≃ Offset (axisBar axis M) where
  toFun := rowOffset M axis
  invFun o := Fin.cast (by simp) (o axis)
  left_inv k := by
    apply Fin.ext
    simp [rowOffset]
  right_inv o := by
    funext j
    apply Fin.ext
    by_cases h : j = axis
    · subst j
      simp [rowOffset]
    · have ho := (o j).isLt
      have hw : (axisBar axis M j : ℕ) = 1 := by simp [axisBar_other h]
      have ho' : (o j).val < 1 := ho.trans_le (le_of_eq hw)
      simpa [rowOffset, h] using (show (o j).val = 0 by omega).symm

private theorem rowOffset_vector (M : ℕ+) (axis : Fin 2) (k : Fin (M : ℕ)) :
    offsetVector (rowOffsetEquiv M axis k) = Pi.single axis (k.val : ℤ) := by
  funext j
  by_cases h : j = axis
  · subst j
    simp [rowOffsetEquiv, rowOffset, offsetVector]
  · simp [rowOffsetEquiv, rowOffset, offsetVector, h]

private theorem anchorAtHeight_add_transverse (p : Site 2) (z : ℤ) (axis : Fin 2) (x : ℤ) :
    anchorAtHeight (p + Pi.single axis x) z =
      anchorAtHeight p z + Pi.single axis.succ x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · by_cases h : i = axis
    · subst i
      simp
    · have h' : i.succ ≠ axis.succ := fun he => h (Fin.succ_injective _ he)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem physicalRow_inventory (M : ℕ+) (axis : Fin 2) (p : Site 2) (a height : ℕ) (z : ℤ)
    (ha : Nat.ModEq (M : ℕ) a 1) (hz : (height : ℤ) ≡ z [ZMOD (M : ℕ)]) :
    placedInventory M (Finset.univ : Finset (Offset (axisBar axis M)))
      (fun o => ⟨macroCellAnchor p a o, height⟩) = phaseRow M axis (anchorAtHeight p z) := by
  rw [placedInventory_eq_sum]
  simp_rw [macroCell_kind_eq_unitPhase M a ha p _ height z hz]
  rw [← (rowOffsetEquiv M axis).sum_comp
    (fun o => ({atom M (anchorAtHeight (p + offsetVector o) z)} : Inventory M))]
  simp_rw [rowOffset_vector, anchorAtHeight_add_transverse]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => inventoryAtom M (anchorAtHeight p z + Pi.single axis.succ (k : ℤ))) (M : ℕ)



/-- Phase zero is represented by a real, positive-height column of type M. -/
theorem phaseZero_kind (M : ℕ+) (p : Site 2) :
    (PlacedParticle.mk p (M : ℕ)).kind M = atom M (anchorAtHeight p 0) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact phase_congr M (Int.modEq_zero_iff_dvd.mpr (dvd_refl _))



end ContinuousRectangleTilings.TypedParticle


