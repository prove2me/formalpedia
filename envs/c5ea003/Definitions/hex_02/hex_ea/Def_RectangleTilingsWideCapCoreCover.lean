-- Prove2me | Definitions.hex_02.hex_ea.Def_RectangleTilingsWideCapCoreCover
-- name    : RectangleTilingsWideCapCoreCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:56:09.160822+00:00
-- url     : https://prove2.me/theorems/02ea37d0-9ba2-5e31-a896-a4b97177dc73
-- title:
--   RectangleTilingsWideCapCoreCover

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_f3.hex_e1.Def_RectangleTilingsWideFiniteCutCompression
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A spaced literal cap-core chart has a count-controlled auxiliary
cover with arbitrarily wide true primitive boxes. The template alphabet
and number of primitives stay fixed while the requested width grows. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem exists_uniform_wideCapCoreCover_with_cut_gaps (M : ℕ+) (chartCount levelCount : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {V : Finset (Site 3)} (A : ExteriorFatChart fat V) (levels : Fin 3 → Finset ℤ)
      (late : ℕ) (stride : ℤ),
    A.count ≤ chartCount → 1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    (∀ j, (levels j).Nonempty ∧ (levels j).card ≤ levelCount) →
    (∀ j, ∀ x ∈ levels j, ∀ y ∈ levels j, x < y → stride * ((fat : ℤ) + (M : ℤ)) ≤ y - x) →
    (∀ v, UsesCuts levels (A.cell v)) → finiteRegionCharge (periodPalette M) V = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit V,
      (∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ p j x, x ∈ levels j →
        ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
        ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|) := by
  obtain ⟨_, _, compile⟩ := exists_uniform_chartAuxiliaryCover M 1
  obtain ⟨fat, _, limit, hFat, _, compile⟩ := compile chartCount 0 0 levelCount
  refine ⟨fat, limit, hFat, ?_⟩
  intro V A levels late stride hCount hStride hLate hStrideM hLevels hSpace hCells hZero
  let W (j : Fin 3) := Classical.choice (exists_wideFiniteCutCompression (levels j) M fat stride hFat hStride hStrideM (hSpace j))
  have prepare (j : Fin 3) := (W j).as_finiteCutCompression hFat hStride (hLevels j).1
  choose D hD hMaps using prepare
  let φ (j : Fin 3) := (W j).stretch
  have hφ (j : Fin 3) : StrictMono (φ j) := (W j).mono hStride
  have hFatI : (0 : ℤ) < fat := Int.ofNat_lt.mpr hFat
  let core := Finset.univ.biUnion fun v => (compressCutBox D (A.cell v)).finsetCells
  let chart : ExteriorFatChart fat core := A.compressCuts D hFatI le_rfl hCells
  let L (j : Fin 3) := (levels j).image (D j).compressed
  have hL (j : Fin 3) : (L j).card ≤ levelCount := Finset.card_image_le.trans (hLevels j).2
  have hLC (v : Fin chart.count) : UsesCuts L (chart.cell v) := fun j =>
    ⟨Finset.mem_image_of_mem _ (hCells v j).1, Finset.mem_image_of_mem _ (hCells v j).2⟩
  have hCharge : finiteRegionCharge (periodPalette M) core = 0 :=
    (A.charge_compressCuts D (periodPalette_twoAxisCondition M) (periodPalette_side_dvd M) hFatI le_rfl hCells).trans hZero
  let emptyHoles (_ : Fin chart.count) (p : Fin 0) : HalfOpenLatticeBox 3 := Fin.elim0 p
  have hShell : core \ Finset.univ.biUnion (fun v : Fin chart.count =>
      Finset.univ.biUnion (fun p : Fin 0 => (emptyHoles v p).finsetCells)) = core := by
    apply Finset.sdiff_eq_self_of_disjoint
    apply Finset.disjoint_left.mpr
    intro _ _ h
    obtain ⟨_, _, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, _, _⟩ := Finset.mem_biUnion.mp hv
    exact p.elim0
  obtain ⟨H, _⟩ := compile chart (fun _ => 0) emptyHoles L hCount (fun _ => le_rfl)
    (fun _ p => p.elim0) (fun _ p => p.elim0) (fun _ p => p.elim0) (fun _ p => p.elim0)
    hL hLC (fun _ p => p.elim0) (hShell.symm ▸ hCharge)
  let H' := H.castRegion hShell
  have hWide (j : Fin 3) (x y : ℤ) (hxy : x < y) : (late : ℤ) ≤ φ j y - φ j x := by
    have h := (W j).expands x y hxy.le
    have hb := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ y - x by omega) (show 0 ≤ stride by omega)
    rw [mul_one] at hb
    exact hLate.trans (hb.trans h)
  obtain ⟨Hwide, _, hWidth, hImage⟩ := H'.widen_by_stretch_with_endpoints φ hφ (fun j => (W j).admissible) hWide Nat.one_pos
  have hMap (j : Fin 3) (u : ℤ) (hu : u ∈ levels j) : φ j ((D j).compressed u) = u := by
    rw [hD j]
    exact (W j).recovers u hu
  have hReturn : stretchRegion φ core = V := by
    change stretchRegion φ (Finset.univ.biUnion fun v => (compressCutBox D (A.cell v)).finsetCells) = V
    rw [stretchRegion_biUnion]
    calc
      _ = Finset.univ.biUnion (fun v => (A.cell v).finsetCells) := by
        apply Finset.biUnion_congr rfl
        intro v _
        rw [stretchRegion_box _ hφ]
        congr 1
        apply HalfOpenLatticeBox.ext <;> funext j
        · exact hMap j _ (hCells v j).1
        · exact hMap j _ (hCells v j).2
      _ = V := A.cover
  have hCutGap (j : Fin 3) (z : ℤ) {u : ℤ} (hu : u ∈ levels j) :
      φ j z = u ∨ (late : ℤ) ≤ |φ j z - u| := by
    rw [← hMap j u hu]
    rcases lt_trichotomy z ((D j).compressed u) with hl | he | hh
    · right
      have h := hWide j _ _ hl
      rw [abs_of_nonpos (sub_nonpos.mpr ((hφ j) hl).le)]
      omega
    · exact Or.inl (congrArg (φ j) he)
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr ((hφ j) hh).le)]
      exact hWide j _ _ hh
  refine ⟨Hwide.castRegion hReturn, hWidth, ?_⟩
  intro p j x hx
  obtain ⟨⟨lo, hLo⟩, ⟨hi, hHi⟩⟩ := hImage p j
  change ((Hwide.box p).lower j = x ∨ (late : ℤ) ≤ |(Hwide.box p).lower j - x|) ∧
    ((Hwide.box p).upper j = x ∨ (late : ℤ) ≤ |(Hwide.box p).upper j - x|)
  rw [hLo, hHi]
  exact ⟨hCutGap j lo hx, hCutGap j hi hx⟩



end ContinuousRectangleTilings


