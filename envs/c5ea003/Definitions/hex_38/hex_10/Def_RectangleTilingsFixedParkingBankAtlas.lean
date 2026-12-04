-- Prove2me | Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
-- name    : RectangleTilingsFixedParkingBankAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:29:14.25284+00:00
-- url     : https://prove2.me/theorems/38104403-3830-57a5-98bd-b407f167fc0b
-- title:
--   RectangleTilingsFixedParkingBankAtlas

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_d4.hex_f0.Def_RectangleTilingsEventRecodingProjectedCharge
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c8.hex_a6.Def_RectangleTilingsLargeHoleAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Every address is a stationary obstacle during a birth. An unused
address has an empty literal reserve and an occupied address remembers
its one actual parked rod, with a positive projected complement. -/

set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical

def occupiedFootprint {M : ℕ+} {movie : Fin 4} (X : Option (PeriodicMovieClip M movie)) : Finset (Site 3) :=
  X.elim ∅ (fun R => R.footprint.finsetCells)

theorem exists_positiveFixedParkingBankAtlas_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin) (fat slack : ℕ)
      (clip : ↥(I.product (Finset.univ : Finset (Fin 3))) → Option (PeriodicMovieClip M movie)),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let normal (p : slot) := p.val.2
    let box (p : slot) := L.box p.val
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p X, clip p = some X → X.normal = normal p ∧ X.footprint.IsNestedIn (box p) ∧
      (∀ j, (minimum : ℤ) ≤ X.footprint.upper j - X.footprint.lower j) ∧
      (X.footprint.lower (normal p) = B.lower (normal p) ∨
        (minimum : ℤ) ≤ X.footprint.lower (normal p) - B.lower (normal p)) ∧
      (X.footprint.upper (normal p) = B.upper (normal p) ∨
        (minimum : ℤ) ≤ B.upper (normal p) - X.footprint.upper (normal p)) ∧
      (∀ j ≠ normal p, (box p).lower j + (slack : ℤ) ≤ X.footprint.lower j ∧
        X.footprint.upper j + (slack : ℤ) ≤ (box p).upper j)) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
      (fun p => occupiedFootprint (clip p)) normal, E.box = box := by
  let Q := deleteAxisPalette P movie
  obtain ⟨annulus, hAnnulus, fillAnnulus⟩ := (hP.deleteAxisPalette movie).exists_largeHoleFiller_three
  obtain ⟨rectangle, fillRectangle⟩ := (hP.deleteAxisPalette movie).exists_periodicAxisBoxTiling_uniform_threshold_three
  let minimum := max annulus rectangle
  have ha : annulus ≤ minimum := le_max_left _ _
  have hb : rectangle ≤ minimum := le_max_right _ _
  refine ⟨minimum, hAnnulus.trans_le ha, ?_⟩
  intro M hM τ κ mesh phase B I J O side guard margin L fat slack clip slot normal box
    hSide hSlack hFat hMargin hGuard hPeriod hWide hClip
  have hQ (T : Box 3) (hT : T ∈ Q) (j : Fin 3) : (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
    exact hM R hR (movie.succAbove j)
  have hKey (p : slot) : p.val.1 ∈ I := (Finset.mem_product.mp p.property).1
  have hNest (p : slot) : (box p).IsNestedIn B := L.nested p.val (hKey p)
  have hShort (p : slot) (j : Fin 3) (hj : j ≠ normal p) : (box p).upper j - (box p).lower j = (side : ℤ) :=
    L.transverse_width p.val (hKey p) j hj
  have hSize (p : slot) (j : Fin 3) : (minimum : ℤ) ≤ (box p).upper j - (box p).lower j := by
    by_cases hj : j = normal p
    · subst j
      change (minimum : ℤ) ≤ (L.box p.val).upper p.val.2 - (L.box p.val).lower p.val.2
      rw [L.normal_lower p.val (hKey p), L.normal_upper p.val (hKey p)]
      exact hWide _
    · rw [hShort p j hj]
      exact Int.ofNat_le.mpr hSide
  have hTile (p : slot) : FiniteRegionTiling Q ((box p).finsetCells \ occupiedFootprint (clip p)) := by
    let a := (normal p).succAbove (0 : Fin 2)
    let b := (normal p).succAbove (1 : Fin 2)
    have ha' : a ≠ normal p := Fin.succAbove_ne _ _
    have hb' : b ≠ normal p := Fin.succAbove_ne _ _
    have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
    have hPer : (M : ℤ) ∣ (box p).upper a - (box p).lower a := by
      rw [hShort p a ha']
      exact Int.natCast_dvd_natCast.mpr hPeriod
    cases he : clip p with
    | none =>
        simpa only [occupiedFootprint, Option.elim_none, Finset.sdiff_empty] using
          fillRectangle M hQ (box p) (fun j => (Int.ofNat_le.mpr hb).trans (hSize p j)) ⟨a, hPer⟩
    | some X =>
        obtain ⟨_, hX, hXSize, hXL, hXU, hMargins⟩ := hClip p X he
        change FiniteRegionTiling Q ((box p).finsetCells \ X.footprint.finsetCells)
        have hLeft (j : Fin 3) : X.footprint.lower j = (box p).lower j ∨
            (annulus : ℤ) ≤ X.footprint.lower j - (box p).lower j := by
          by_cases hj : j = normal p
          · subst j
            change X.footprint.lower p.val.2 = (L.box p.val).lower p.val.2 ∨ _
            rw [L.normal_lower p.val (hKey p)]
            exact hXL.imp_right ((Int.ofNat_le.mpr ha).trans ·)
          · refine Or.inr ((Int.ofNat_le.mpr (ha.trans hSlack)).trans ?_)
            have h := (hMargins j hj).1
            omega
        have hRight (j : Fin 3) : X.footprint.upper j = (box p).upper j ∨
            (annulus : ℤ) ≤ (box p).upper j - X.footprint.upper j := by
          by_cases hj : j = normal p
          · subst j
            change X.footprint.upper p.val.2 = (L.box p.val).upper p.val.2 ∨ _
            rw [L.normal_upper p.val (hKey p)]
            exact hXU.imp_right ((Int.ofNat_le.mpr ha).trans ·)
          · exact Or.inr ((Int.ofNat_le.mpr (ha.trans hSlack)).trans (by have h := (hMargins j hj).2; omega))
        have hStrict (j : Fin 3) (hj : j ≠ normal p) : X.footprint.lower j ≠ (box p).lower j := by
          have h := (hMargins j hj).1
          have hs := Int.natCast_pos.mpr ((hAnnulus.trans_le ha).trans_le hSlack)
          omega
        apply fillAnnulus (box p) X.footprint hX (fun j => (Int.ofNat_le.mpr ha).trans (hXSize j))
          hLeft hRight ⟨a, b, hab, Or.inl (hStrict a ha'), Or.inl (hStrict b hb')⟩
        have hBoxZero := (hP.deleteAxisPalette movie).latticeBoxCharge_zero_of_one_multiple_side_three M hQ
          (box p) (fun j => (hNest p j).2.1) a hPer
        rw [finiteRegionCharge_sdiff_of_subset _ _ _ hX.finsetCells_subset, hBoxZero, X.footprint_neutral hP hM, sub_zero]
  refine ⟨{
    box := box
    contains := ?_
    nested := hNest
    positive := fun p j => lt_of_sub_pos ((Int.natCast_pos.mpr (hAnnulus.trans_le ha)).trans_le (hSize p j))
    nonspanning := ?_
    cuts := ?_
    short := ?_
    separated := ?_
    tiling := hTile }, rfl⟩
  · intro p
    cases he : clip p with
    | none => exact Finset.empty_subset _
    | some X => exact ((hClip p X he).2.1).finsetCells_subset
  · intro p
    let a := (normal p).succAbove (0 : Fin 2)
    let b := (normal p).succAbove (1 : Fin 2)
    have strict (j : Fin 3) (hj : j ≠ normal p) : B.lower j < (box p).lower j :=
      (lt_add_of_pos_right _ (Int.natCast_pos.mpr hMargin)).trans_le (L.transverse_margin p.val (hKey p) j hj).1
    exact ⟨a, b, fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h),
      Or.inl (strict a (Fin.succAbove_ne _ _)), Or.inl (strict b (Fin.succAbove_ne _ _))⟩
  · intro p j
    by_cases hj : j = normal p
    · subst j
      exact ⟨Or.inl (L.normal_lower p.val (hKey p)), Or.inr (Or.inl (L.normal_upper p.val (hKey p)))⟩
    · obtain ⟨hl, hu⟩ := L.transverse_phase p.val (hKey p) j hj
      obtain ⟨hl', hu'⟩ := L.transverse_margin p.val (hKey p) j hj
      have hn := (hNest p j).2.1
      have hf := Int.ofNat_le.mpr hFat
      change B.lower j + (margin : ℤ) ≤ (box p).lower j at hl'
      change (box p).upper j + (margin : ℤ) ≤ B.upper j at hu'
      exact ⟨Or.inr (Or.inr ⟨hl, by omega, by omega⟩), Or.inr (Or.inr ⟨hu, by omega, by omega⟩)⟩
  · intro p j hj
    have h := hShort p j hj
    change (box p).upper j + 1 - ((box p).lower j - 1) ≤ ((side + 2 : ℕ) : ℤ)
    push_cast
    omega
  · intro p q hn
    exact (L.separated p.property q.property (fun h => hn (Subtype.ext h))).lower_gap (Int.ofNat_le.mpr hGuard)

end ContinuousRectangleTilings.PreselectedTransverseLanes


