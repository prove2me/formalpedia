-- Prove2me | Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
-- name    : RectangleTilingsStageJoins
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:57.28901+00:00
-- url     : https://prove2.me/theorems/d0523045-f753-580c-9375-0ede3240a77d
-- title:
--   RectangleTilingsStageJoins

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
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Literal, positive joins between stages

The old tail and new prefix are adjacent prisms over one footprint.
Their union is one interval. Matching residues and a periodic first
stage make its thickness divisible by the common period.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem tailPrismCells_append {n : ℕ} (F : Finset (Site n)) (start : ℤ) (l r : ℕ) :
    Disjoint (tailPrismCells start l F) (tailPrismCells (start + (l : ℤ)) r F) ∧
      tailPrismCells start l F ∪ tailPrismCells (start + (l : ℤ)) r F =
        tailPrismCells start (l + r) F := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge ((mem_tailPrismCells _ _ _ u).mp hv).1)
      ((mem_tailPrismCells _ _ _ u).mp hu).2.1
  · ext u
    simp only [Finset.mem_union, mem_tailPrismCells, Nat.cast_add]
    constructor
    · rintro (⟨hla, hlu, hF⟩ | ⟨hra, hru, hF⟩) <;> exact ⟨by omega, by omega, hF⟩
    · rintro ⟨ha, hb, hF⟩
      by_cases hu : u 0 < start + (l : ℤ)
      · exact Or.inl ⟨ha, hu, hF⟩
      · exact Or.inr ⟨by omega, by omega, hF⟩

theorem phaseCorrect_join_length_dvd (M H before after : ℕ) (hh : before ≤ H)
    (hH : M ∣ H) (hphase : Nat.ModEq M before after) :
    M ∣ H - before + after := by
  have hHi : (M : ℤ) ∣ (H : ℤ) := by exact_mod_cast hH
  have hph : (M : ℤ) ∣ (after : ℤ) - (before : ℤ) :=
    (Int.natCast_modEq_iff.mpr hphase).dvd
  apply Int.natCast_dvd_natCast.mp
  have he : ((H - before + after : ℕ) : ℤ) = (H : ℤ) + ((after : ℤ) - (before : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_sub hh]
    ring
  rw [he]
  exact dvd_add hHi hph

/-- The old tail and new prefix meet exactly at the stage boundary,
and their union retains the literal endpoints. -/
theorem tailPrismCells_join {n : ℕ} (F : Finset (Site n)) (start : ℤ)
    (H before after : ℕ) (hbefore : before ≤ H) :
    let oldTail := tailPrismCells (start + (before : ℤ)) (H - before) F
    let newPrefix := tailPrismCells (start + (H : ℤ)) after F
    Disjoint oldTail newPrefix ∧ oldTail ∪ newPrefix =
      tailPrismCells (start + (before : ℤ)) (H - before + after) F := by
  have he : start + (before : ℤ) + ((H - before : ℕ) : ℤ) = start + (H : ℤ) := by
    rw [Nat.cast_sub hbefore]
    ring
  simpa only [he] using tailPrismCells_append F (start + (before : ℤ)) (H - before) after

/-- A phase-correct join over a fat two-dimensional footprint is
positively tileable by the three-dimensional palette. -/
theorem TwoAxisCondition.exists_phaseCorrect_join_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (B : HalfOpenLatticeBox 2) (start : ℤ) (H before after : ℕ),
      (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      before ≤ H → M ∣ H → Nat.ModEq M before after → cutoff ≤ H - before + after →
      FiniteRegionTiling P (tailPrismCells (start + (before : ℤ)) (H - before) B.finsetCells ∪
        tailPrismCells (start + (H : ℤ)) after B.finsetCells) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, fun B start H before after hB hbefore hH hphase hfat => ?_⟩
  rw [(tailPrismCells_join B.finsetCells start H before after hbefore).2, tailPrismCells_box]
  apply hfill
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tailPrismBox] using (Int.ofNat_le.mpr hfat)
    · simpa [tailPrismBox] using hB j
  · refine ⟨0, ?_⟩
    have hd : (M : ℤ) ∣ ((H - before + after : ℕ) : ℤ) := by
      exact_mod_cast phaseCorrect_join_length_dvd M H before after hbefore hH hphase
    simpa [tailPrismBox] using hd

theorem extrudedRegion_append (i : Fin 4) (F : Finset (Site 3)) (start : ℤ) (l r : ℕ) :
    Disjoint (extrudedRegion i start l F) (extrudedRegion i (start + (l : ℤ)) r F) ∧
      extrudedRegion i start l F ∪ extrudedRegion i (start + (l : ℤ)) r F =
        extrudedRegion i start (l + r) F := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge ((mem_extrudedRegion _ _ _ _ u).mp hv).1)
      ((mem_extrudedRegion _ _ _ _ u).mp hu).2.1
  · ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Nat.cast_add]
    constructor
    · rintro (⟨hla, hlu, hF⟩ | ⟨hra, hru, hF⟩) <;> exact ⟨by omega, by omega, hF⟩
    · rintro ⟨ha, hb, hF⟩
      by_cases hu : u i < start + (l : ℤ)
      · exact Or.inl ⟨ha, hu, hF⟩
      · exact Or.inr ⟨by omega, by omega, hF⟩

/-- The corresponding four-dimensional array join tiles by the
recorded original type, through its exact combined height. -/
theorem ProjectedArray.phaseCorrect_arrayJoin_positive {P : Finset (Box 4)} (M : ℕ)
    (i : Fin 4) (a : ProjectedArray.Atom P) (scale : ℕ) (start : ℤ) (H after : ℕ)
    (hMi : (a.tile.val i : ℕ) ∣ M) (hbefore : a.height ≤ H)
    (hH : M ∣ H) (hphase : Nat.ModEq M a.height after) :
    let base := (ProjectedArray.arrayFootprint i a scale).finsetCells
    let oldTail := extrudedRegion i (start + (a.height : ℤ)) (H - a.height) base
    let newPrefix := extrudedRegion i (start + (H : ℤ)) after base
    Disjoint oldTail newPrefix ∧ FiniteRegionTiling P (oldTail ∪ newPrefix) := by
  let base := (ProjectedArray.arrayFootprint i a scale).finsetCells
  have he : start + (a.height : ℤ) + ((H - a.height : ℕ) : ℤ) = start + (H : ℤ) := by
    rw [Nat.cast_sub hbefore]
    ring
  have hjoin := extrudedRegion_append i base (start + (a.height : ℤ)) (H - a.height) after
  rw [he] at hjoin
  refine ⟨hjoin.1, ?_⟩
  change FiniteRegionTiling P (extrudedRegion i (start + (a.height : ℤ)) (H - a.height) base ∪ _)
  rw [hjoin.2]
  have hb : extrudedRegion i (start + (a.height : ℤ)) (H - a.height + after) base =
      (extrudedBox i (start + (a.height : ℤ)) (H - a.height + after)
        (ProjectedArray.arrayFootprint i a scale)).finsetCells := extrudedRegion_box _ _ _ _
  rw [hb]
  exact ProjectedArray.arrayPeriodicJoin_positive M i a scale (start + (a.height : ℤ)) _
    hMi (phaseCorrect_join_length_dvd M H a.height after hbefore hH hphase)

end ContinuousRectangleTilings


