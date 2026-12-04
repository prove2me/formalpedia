-- Prove2me | Definitions.hex_58.hex_32.Def_RectangleTilingsCompressProtectedChart
-- name    : RectangleTilingsCompressProtectedChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:00:18.716514+00:00
-- url     : https://prove2.me/theorems/58324714-5b74-58d5-8ea9-ba9024590e7a
-- title:
--   RectangleTilingsCompressProtectedChart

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The common compressed atlas retains protected full face contacts. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

variable {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
  (C : ∀ j, FiniteCutCompression (levels j) period keep)

private theorem cut_recover_equal (j : Fin 3) {x y : ℤ}
    (hx : x ∈ levels j) (hy : y ∈ levels j) (h : (C j).compressed x = (C j).compressed y) : x = y := by
  simpa only [(C j).recovers x hx, (C j).recovers y hy] using congrArg (C j).stretch h

/-- Compression preserves exactly the face contacts at every requested
positive fatness up to its retained displacement floor. -/
theorem compressCutBox_fatFace_iff {B D : HalfOpenLatticeBox 3}
    (hB : UsesCuts levels B) (hD : UsesCuts levels D) {fat : ℤ}
    (hFat : 0 ≤ fat) (hKeep : fat ≤ keep) :
    FatRectangularFaceAdjacent fat (compressCutBox C B) (compressCutBox C D) ↔
      FatRectangularFaceAdjacent fat B D := by
  refine ⟨?_, compressCutBox_fatFace C hB hD hFat hKeep⟩
  rintro ⟨i, hPlane, hTangent⟩
  refine ⟨i, hPlane.imp (cut_recover_equal C i (hB i).2 (hD i).1)
    (cut_recover_equal C i (hD i).2 (hB i).1), ?_⟩
  intro j hj
  let l := max (B.lower j) (D.lower j)
  let u := min (B.upper j) (D.upper j)
  have hl : l ∈ levels j ∧ (C j).compressed l =
      max ((compressCutBox C B).lower j) ((compressCutBox C D).lower j) := by
    by_cases h : B.lower j ≤ D.lower j
    · have hc := ((C j).compressed_le_iff (hB j).1 (hD j).1).mpr h
      exact ⟨by simpa only [l, max_eq_right h] using (hD j).1,
        by simp only [l, max_eq_right h, compressCutBox, max_eq_right hc]⟩
    · have he := le_of_not_ge h
      have hc := ((C j).compressed_le_iff (hD j).1 (hB j).1).mpr he
      exact ⟨by simpa only [l, max_eq_left he] using (hB j).1,
        by simp only [l, max_eq_left he, compressCutBox, max_eq_left hc]⟩
  have hu : u ∈ levels j ∧ (C j).compressed u =
      min ((compressCutBox C B).upper j) ((compressCutBox C D).upper j) := by
    by_cases h : B.upper j ≤ D.upper j
    · have hc := ((C j).compressed_le_iff (hB j).2 (hD j).2).mpr h
      exact ⟨by simpa only [u, min_eq_left h] using (hB j).2,
        by simp only [u, min_eq_left h, compressCutBox, min_eq_left hc]⟩
    · have he := le_of_not_ge h
      have hc := ((C j).compressed_le_iff (hD j).2 (hB j).2).mpr he
      exact ⟨by simpa only [u, min_eq_right he] using (hD j).2,
        by simp only [u, min_eq_right he, compressCutBox, min_eq_right hc]⟩
  have ht := hTangent j hj
  rw [← hu.2, ← hl.2] at ht
  have hOrd := ((C j).compressed_le_iff hl.1 hu.1).mp (by omega)
  exact ht.trans ((C j).distances l hl.1 u hu.1 hOrd).2

theorem ExteriorFatChart.compressCuts_holeClear {region : Finset (Site 3)} {fat : ℤ}
    (A : ExteriorFatChart fat region) (hFat : 0 < fat) (hKeep : fat ≤ keep)
    (hCuts : ∀ v, UsesCuts levels (A.cell v)) (v : Fin A.count)
    (B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B) (clearance : ℕ) (hClear : clearance ≤ keep)
    (hGeometry : A.HoleClear clearance v B) :
    (A.compressCuts C hFat hKeep hCuts).HoleClear clearance v (compressCutBox C B) := by
  let D := A.compressCuts C hFat hKeep hCuts
  have hClear' : (clearance : ℤ) ≤ keep := Int.ofNat_le.mpr hClear
  have hNN := Int.natCast_nonneg clearance
  have hGap (j : Fin 3) {x y : ℤ} (hx : x ∈ levels j) (hy : y ∈ levels j)
      (hg : (clearance : ℤ) ≤ y - x) : (clearance : ℤ) ≤ (C j).compressed y - (C j).compressed x :=
    (le_min hClear' hg).trans ((C j).distances x hx y hy (by omega)).1
  have hClosed (j : Fin 3) (side : Bool) (hOld : A.closedFace v j side) :
      D.closedFace v j side := by
    intro w hAdj
    have ht := (compressCutBox_fatFace_iff C (hCuts v) (hCuts w) hFat.le hKeep).mp hAdj
    have hOrig := hOld w ht
    cases side
    · intro h
      exact hOrig (cut_recover_equal C j (hCuts v j).1 (hCuts w j).2 h)
    · intro h
      exact hOrig (cut_recover_equal C j (hCuts v j).2 (hCuts w j).1 h)
  intro j
  obtain ⟨hL, hU⟩ := hGeometry j
  refine ⟨?_, ?_⟩
  · exact hL.elim
      (fun ⟨he, hClosedOld⟩ => Or.inl ⟨congrArg (C j).compressed he, hClosed j false hClosedOld⟩)
      (fun hGapOld => Or.inr (hGap j (hCuts v j).1 (hB j).1 hGapOld))
  · exact hU.elim
      (fun ⟨he, hClosedOld⟩ => Or.inl ⟨congrArg (C j).compressed he, hClosed j true hClosedOld⟩)
      (fun hGapOld => Or.inr (hGap j (hB j).2 (hCuts v j).2 hGapOld))

end ContinuousRectangleTilings


