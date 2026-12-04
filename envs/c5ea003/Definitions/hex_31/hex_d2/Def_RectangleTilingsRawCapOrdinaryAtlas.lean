-- Prove2me | Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
-- name    : RectangleTilingsRawCapOrdinaryAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:11:01.549602+00:00
-- url     : https://prove2.me/theorems/31d272e4-b977-5ebc-a077-e346d32f71bf
-- title:
--   RectangleTilingsRawCapOrdinaryAtlas

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_ae.hex_cd.Def_RectangleTilingsFixedRunParkingWaitingData
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_72.hex_65.Def_RectangleTilingsOrdinaryStationaryFamily
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive ordinary charts around the literal, still unparked cap rods.
Only a single transverse helper direction needs a late wall margin. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags

theorem exists_rawCapOrdinaryAtlas_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
      {α ν : Type} (B : HalfOpenLatticeBox 3) (mesh fat rawBound rodMinimum rodClearance : ℕ)
      (clip : α → PeriodicMovieClip M movie) (helper : α → Fin 3)
      (native : ν → HalfOpenLatticeBox 3) (nativeGap : ℤ),
    threshold ≤ mesh → fat ≤ mesh → (M : ℕ) ∣ mesh →
    threshold ≤ rodMinimum → threshold ≤ rodClearance →
    (∀ j, (rawBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ p, StationaryUnaryRod B (clip p) rodMinimum rawBound rodClearance) →
    (∀ p, 4 * (mesh : ℤ) ≤ (clip p).footprint.lower (helper p) - B.lower (helper p) ∧
      4 * (mesh : ℤ) ≤ B.upper (helper p) - (clip p).footprint.upper (helper p)) →
    (Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (1 + 8 * (mesh : ℤ))) →
    (∀ q p, (native q).SeparatedBy (clip p).footprint (nativeGap + 4 * (mesh : ℤ))) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (rawBound + 8 * mesh + 2)
      (fun p => (clip p).footprint.finsetCells) (fun p => (clip p).normal),
      (∀ p, (clip p).footprint.IsNestedIn (E.box p)) ∧
      (∀ p j, (clip p).footprint.lower j - (E.box p).lower j ≤ 4 * (mesh : ℤ) ∧
        (E.box p).upper j - (clip p).footprint.upper j ≤ 4 * (mesh : ℤ)) ∧
      ∀ q p, (native q).SeparatedBy (E.box p) nativeGap := by
  obtain ⟨cutoff, hCutoff, build⟩ := (hP.deleteAxisPalette movie).exists_positiveOrdinaryStationaryFamily_three
  refine ⟨cutoff, hCutoff, ?_⟩
  intro M hM α ν B mesh fat rawBound rodMinimum rodClearance clip helper native nativeGap
    hMesh hFat hMeshPeriod hMinimum hClearance hRoom hRod hHelper hPair hNative
  have hProjected (Q : Box 3) (hQ : Q ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (Q j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hQ
    exact hM T hT (movie.succAbove j)
  have hWidth (p : α) (j : Fin 3) : (cutoff : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j :=
    (Int.ofNat_le.mpr hMinimum).trans ((hRod p).minWidth j)
  have hClear : (cutoff : ℤ) ≤ rodClearance := Int.ofNat_le.mpr hClearance
  have hWall (p : α) (j : Fin 3) :
      (((clip p).footprint.lower j = B.lower j) ∨
        (cutoff : ℤ) ≤ (clip p).footprint.lower j - B.lower j) ∧
      (((clip p).footprint.upper j = B.upper j) ∨
        (cutoff : ℤ) ≤ B.upper j - (clip p).footprint.upper j) := by
    by_cases h : j = (clip p).normal
    · subst j
      exact ⟨(hRod p).normal.1.imp id hClear.trans, (hRod p).normal.2.imp id hClear.trans⟩
    · obtain ⟨hl, hu⟩ := (hRod p).transverse j h
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨E, hNest, hCuts, hGrow, hShort, hApart, hAvoid, hTile⟩ :=
    build M hProjected B 0 mesh fat rawBound nativeGap hMesh hFat hMeshPeriod
      (fun p => (clip p).footprint) (fun p => (clip p).normal) helper native
      (fun p => (hRod p).nested) hWidth (fun p j => (hWall p j).1) (fun p j => (hWall p j).2)
      (fun p => (hRod p).maxWidth) hRoom (fun p => (hHelper p).1) (fun p => (hHelper p).2)
      (fun p => (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hProjected
        (clip p).footprint (clip p).ordered (clip p).normal (clip p).periodic)
      hPair hNative
  refine ⟨{
    box := E
    contains := fun p => (hNest p).1.finsetCells_subset
    nested := fun p => (hNest p).2.1
    positive := ?_
    nonspanning := fun p => (hNest p).2.2
    cuts := hCuts
    short := ?_
    separated := hApart
    tiling := hTile }, fun p => (hNest p).1, hGrow, hAvoid⟩
  · intro p j
    have hPos := sub_pos.mp ((Int.natCast_pos.mpr hCutoff).trans_le (hWidth p j))
    exact ((hNest p).1 j).1.trans_lt (hPos.trans_le ((hNest p).1 j).2.2)
  · intro p j hj
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hShort p j hj

end ContinuousRectangleTilings


