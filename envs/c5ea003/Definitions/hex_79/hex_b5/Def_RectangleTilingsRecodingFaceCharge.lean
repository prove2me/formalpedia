-- Prove2me | Definitions.hex_79.hex_b5.Def_RectangleTilingsRecodingFaceCharge
-- name    : RectangleTilingsRecodingFaceCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:53:35.456823+00:00
-- url     : https://prove2.me/theorems/79b532af-f911-5106-8102-d95080032a40
-- title:
--   RectangleTilingsRecodingFaceCharge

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_28.hex_ad.Def_RectangleTilingsPeriodicStreamPair
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Recode straight streams at literal movie faces without changing their normal supports. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings





/-- A box with a periodic normal width retains its full original charge
under a phase translation perpendicular to that normal. -/
theorem TwoAxisCondition.latticeBoxCharge_translate_periodic_four_of_normal {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (normal : Fin 4) (B : HalfOpenLatticeBox 4)
    (hB : ∀ j, B.lower j ≤ B.upper j) (hNormal : (M : ℤ) ∣ B.upper normal - B.lower normal)
    (δ : Site 4) (hδ : ∀ j, (M : ℤ) ∣ δ j) (hδNormal : δ normal = 0) :
    finiteRegionCharge P (B.translate δ).finsetCells = finiteRegionCharge P B.finsetCells := by
  let length := (B.upper normal - B.lower normal).toNat
  have hLen : (length : ℤ) = B.upper normal - B.lower normal :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB normal))
  let cross := projectedLatticeBox B normal
  let shift := normal.removeNth δ
  have hProj (j : Fin 3) : cross.lower j ≤ cross.upper j := hB (normal.succAbove j)
  have hPeriod (R : Box 4) (hR : R ∈ P) : (R normal : ℕ) ∣ length :=
    (hM R hR normal).trans (Int.natCast_dvd_natCast.mp (hLen.symm ▸ hNormal))
  have hBox : extrudedBox normal (B.lower normal) length cross = B :=
    extrudedBox_projected_eq_of_normal_endpoints B normal _ _ rfl (by rw [hLen]; ring)
  have hShiftedProj : projectedLatticeBox (B.translate δ) normal = cross.translate shift := rfl
  have hShiftedBox : extrudedBox normal (B.lower normal) length (cross.translate shift) = B.translate δ := by
    rw [← hShiftedProj]
    apply extrudedBox_projected_eq_of_normal_endpoints
    · change δ normal + B.lower normal = _
      rw [hδNormal, zero_add]
    · change δ normal + B.upper normal = _
      rw [hδNormal, zero_add, hLen]
      ring
  let Q := ContinuousRectangleTilings.deleteAxisPalette P normal
  have hQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ M := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (normal.succAbove j)
  rw [← hShiftedBox, ← hBox, ← extrudedRegion_box, ← extrudedRegion_box,
    ← projectedExtrusionChargeMap_finiteRegion P normal _ _ hPeriod,
    ← projectedExtrusionChargeMap_finiteRegion P normal _ _ hPeriod]
  simp only [extrudedBox_normal_lower]
  exact congrArg (projectedExtrusionChargeMap P normal (B.lower normal) length hPeriod)
    ((hP.deleteAxisPalette normal).latticeBoxCharge_translate_periodic_three M hQ cross hProj shift
      (fun j => hδ (normal.succAbove j)))

/-- Two complementary movie clips can be placed in different lanes and
on opposite ends of a periodic slab. The shift is measured in the
literal three-dimensional movie base. -/
theorem TwoAxisCondition.recodingFacePair_charge_zero_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (movie normal : Fin 4) (hne : normal ≠ movie)
    (F : HalfOpenLatticeBox 3) (hF : ∀ j, F.lower j ≤ F.upper j)
    (hNorm : ∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j)
    (δ : Site 3) (hδ : ∀ j, (M : ℤ) ∣ δ j) (hKeep : ∀ j, movie.succAbove j = normal → δ j = 0)
    (start : ℤ) (H before after : ℕ) (hH : M ∣ H) (hSum : M ∣ before + after) :
    finiteRegionCharge P (extrudedRegion movie start before F.finsetCells) +
      finiteRegionCharge P (extrudedRegion movie (start + (H : ℤ) - (after : ℤ)) after
        (F.translate δ).finsetCells) = 0 := by
  let tail := extrudedBox movie (start + (before : ℤ)) after F
  let shift : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie ((H : ℤ) - (before : ℤ) - (after : ℤ)) δ
  have hTail : ∀ j, tail.lower j ≤ tail.upper j := extrudedBox_ordered _ _ _ _ hF
  have hShift (j : Fin 4) : (M : ℤ) ∣ shift j := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      change (M : ℤ) ∣ Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie _ _ movie
      rw [Fin.insertNth_apply_same]
      have h := dvd_sub (Int.natCast_dvd_natCast.mpr hH) (Int.natCast_dvd_natCast.mpr hSum)
      push_cast at h
      convert h using 1 <;> ring
    · simpa only [shift, Fin.insertNth_apply_succAbove] using hδ k
  obtain ⟨n, hn⟩ := Fin.exists_succAbove_eq hne
  have hNormal : (M : ℤ) ∣ tail.upper normal - tail.lower normal := by
    rw [← hn]
    simpa only [tail, extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hNorm n hn
  have hKeepNormal : shift normal = 0 := by
    rw [← hn]
    simpa only [shift, Fin.insertNth_apply_succAbove] using hKeep n hn
  have hOut : tail.translate shift =
      extrudedBox movie (start + (H : ℤ) - (after : ℤ)) after (F.translate δ) := by
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simp [HalfOpenLatticeBox.translate, shift, tail]
      ring
    · simp [HalfOpenLatticeBox.translate, shift, tail]
    · simp [HalfOpenLatticeBox.translate, shift, tail]
      ring
    · simp [HalfOpenLatticeBox.translate, shift, tail]
  have hSame := hP.latticeBoxCharge_translate_periodic_four_of_normal M hM normal tail hTail hNormal
    shift hShift hKeepNormal
  rw [hOut, ← extrudedRegion_box, show tail.finsetCells = _ from (extrudedRegion_box _ _ _ _).symm] at hSame
  rw [hSame]
  have hJoin := extrudedRegion_append movie F.finsetCells start before after
  rw [← finiteRegionCharge_union _ _ _ hJoin.1, hJoin.2, extrudedRegion_box]
  let full := extrudedBox movie start (before + after) F
  have hT : ∀ j, full.lower j ≤ full.upper j := extrudedBox_ordered _ _ _ _ hF
  have hNormFull : (M : ℤ) ∣ full.upper normal - full.lower normal := by
    rw [← hn]
    simpa only [full, extrudedBox_transverse_upper, extrudedBox_transverse_lower] using hNorm n hn
  let length := (full.upper normal - full.lower normal).toNat
  have hLen : (length : ℤ) = full.upper normal - full.lower normal :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hT normal))
  have hLength (R : Box 4) (hR : R ∈ P) : (R normal : ℕ) ∣ length :=
    (hM R hR normal).trans (Int.natCast_dvd_natCast.mp (hLen.symm ▸ hNormFull))
  have hBox := extrudedBox_projected_eq_of_normal_endpoints full normal (full.lower normal) length rfl
    (show full.upper normal = full.lower normal + (length : ℤ) by rw [hLen]; ring)
  change finiteRegionCharge P full.finsetCells = 0
  rw [← hBox, ← extrudedRegion_box, ← projectedExtrusionChargeMap_finiteRegion P normal _ _ hLength]
  have hSectionOrder (j : Fin 3) : (projectedLatticeBox full normal).lower j ≤ (projectedLatticeBox full normal).upper j :=
    hT (normal.succAbove j)
  let Q := ContinuousRectangleTilings.deleteAxisPalette P normal
  have hQ (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ M := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (normal.succAbove j)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne.symm
  have hWidth : (M : ℤ) ∣ (projectedLatticeBox full normal).upper m - (projectedLatticeBox full normal).lower m := by
    change (M : ℤ) ∣ full.upper (normal.succAbove m) - full.lower (normal.succAbove m)
    rw [hm]
    simpa only [full, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hSum
  rw [(hP.deleteAxisPalette normal).finiteRegionCharge_periodicSide_three M hQ _ hSectionOrder m hWidth, map_zero]

end ContinuousRectangleTilings


