-- Prove2me | Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
-- name    : RectangleTilingsActualWholeClassSelection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:28:38.167704+00:00
-- url     : https://prove2.me/theorems/96ca9abc-7d56-5aa4-88fe-21904281fa11
-- title:
--   RectangleTilingsActualWholeClassSelection

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses

/-!
# Coherent whole-class route selection with actual pointwise witnesses

A fixed relative phase and actual numerical joint rank identify a class.
The template fatness comes from the actual macro mesh. Existence of all
active-axis route metadata is derived from the actual finite-graph route
theorem, and chart congruence gives the coherent selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem ActualAlignedFiber.fringe_ge_mesh {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (i : Fin d) : (R i : ℕ) ≤ (T.family.fringe i : ℕ) := by
  have hbox := congrArg (fun B : HalfOpenLatticeBox d => B.upper i-B.lower i) (T.copy_box T.family.zeroIndex)
  simp only [AlignedAnchorClass.copyBox, runGeometryBox, add_sub_cancel_left] at hbox
  change (T.family.fringe i : ℤ) =
    (offsetVector phase i+((T.lower+offsetVector T.family.zeroIndex) i+T.shape.upper i+1)*(R i : ℤ))-
      (offsetVector phase i+((T.lower+offsetVector T.family.zeroIndex) i+T.shape.lower i)*(R i : ℤ)) at hbox
  have he : (T.family.fringe i : ℤ) = (T.shape.upper i-T.shape.lower i+1)*(R i : ℤ) := by
    calc
      _ = _ := hbox
      _ = _ := by ring
  have hown := ((T.copy_class T.family.zeroIndex (T.lower+offsetVector T.family.zeroIndex)).mpr
    (MacroMergeEquivalent.refl _ _)) i
  change (T.lower+offsetVector T.family.zeroIndex) i+T.shape.lower i ≤ (T.lower+offsetVector T.family.zeroIndex) i ∧
    (T.lower+offsetVector T.family.zeroIndex) i ≤ (T.lower+offsetVector T.family.zeroIndex) i+T.shape.upper i at hown
  have hd : 0 ≤ T.shape.upper i-T.shape.lower i := by omega
  have hm := mul_nonneg hd (show (0 : ℤ) ≤ (R i : ℤ) from Nat.cast_nonneg _)
  have hge : (R i : ℤ) ≤ (T.family.fringe i : ℤ) := by rw [he]; nlinarith
  exact_mod_cast hge

def HasActualClassProfile {nearFactor gap reach : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (R : Box 4) (margin : ℕ) (x : FreeBinaryShift 4) (anchor : Site 4)
    (relativePhase : Offset R) (rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
  ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin anchor,
    relativeRunPhase R phase anchor = relativePhase ∧ jointLabelRankCode label.val = rank

theorem hasActualClassProfile_congr {nearFactor gap reach window : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hwindow : reach+4*F.scale ≤ window)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
    (relativePhase : Offset R) (rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    HasActualClassProfile (reach:=reach) F R margin x p relativePhase rank ↔
      HasActualClassProfile (reach:=reach) F R margin y q relativePhase rank := by
  have transport {x y : FreeBinaryShift 4} {p q : Site 4}
      (he : normalizedCoarseChartCode F window x p = normalizedCoarseChartCode F window y q)
      (hc : HasActualClassProfile (reach:=reach) F R margin x p relativePhase rank) :
      HasActualClassProfile (reach:=reach) F R margin y q relativePhase rank := by
    obtain ⟨phase, label, hp, hr⟩ := hc
    obtain ⟨label', hl⟩ := exists_actualOwnerJointLabel_transport F he R phase margin p hscale
      (CoordinateDistLE.refl 0 p) (by omega) (hexcl x phase) (hexcl y _) label
    have hnew : HasActualClassProfile (reach:=reach) F R margin y (q-p+p) relativePhase rank :=
      ⟨translateRunPhase R (q-p) phase, label', (relativeRunPhase_translate R (q-p) p phase).trans hp, hl.trans hr⟩
    simpa only [sub_add_cancel] using hnew
  exact ⟨transport he, transport he.symm⟩

def WholeClassProfileSelectionValid {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (relativePhase : Offset R) (rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (x : FreeBinaryShift 4) (anchor : Site 4) :
    Option (WholeClassRunTuple P R M base h0 A window N) → Prop
  | none => ¬HasActualClassProfile (reach:=reach) F R margin x anchor relativePhase rank
  | some data => data.IsRealized F margin hexcl x anchor ∧ data.phase=relativePhase ∧ data.rank=rank

/-- One actual template, with all its active-axis routes, is selected per
existing class profile. There is no abstract pointwise-existence or
metadata-congruence premise. -/
theorem exists_actual_coherent_whole_class_selection
    {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2*meshBound ≤ base) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (relativePhase : Offset R) (rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    ∃ selected : FreeBinaryShift 4 → Site 4 →
        Option (WholeClassRunTuple P R M base h0 A (reach+5*F.scale) (actualCoarseChartBound 4 (4+A))),
      (∀ x p, WholeClassProfileSelectionValid F margin hexcl relativePhase rank x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A (reach+5*F.scale) (actualCoarseChartBound 4 (4+A)))),
        ∀ x p, selected x p ∈ catalogue := by
  have hbase : h0 ≤ base := (hminmesh 0).trans ((hmesh 0).trans (by omega))
  apply exists_coherent_relative_chart_selection F (reach+5*F.scale)
    (WholeClassProfileSelectionValid F margin hexcl relativePhase rank)
  · intro x p
    by_cases hp : HasActualClassProfile (reach:=reach) F R margin x p relativePhase rank
    · obtain ⟨phase, label, hphase, hrank⟩ := hp
      have hfat (j : Fin 4) : h0 ≤ ((localCatalogueFamily F x R phase reach margin (hexcl x phase) p label).family.fringe j : ℕ) :=
        (hminmesh j).trans ((localCatalogueFamily F x R phase reach margin (hexcl x phase) p label).fringe_ge_mesh j)
      obtain ⟨template⟩ := exists_actual_variableRunTemplate F x R phase reach margin (hexcl x phase) p label
        hmesh M base h0 hMpos hbase hmeshBase hfat
      obtain ⟨data, hd, hdp, hdr, _, _⟩ := exists_actual_whole_class_run_tuple (window:=reach+5*F.scale) F x P R phase margin hexcl p label template
        h0pos hMpos hmesh hreach hscale hreachScale (by omega) hP original hAR hM
      exact ⟨some data, hd, hdp.trans hphase, hdr.trans hrank⟩
    · exact ⟨none, hp⟩
  · intro x p y q he data
    cases data with
    | none => exact not_congr (hasActualClassProfile_congr F R margin hexcl hscale (by omega) he relativePhase rank)
    | some data => exact and_congr (data.isRealized_congr F margin hexcl hscale (by omega) he) Iff.rfl

end ContinuousRectangleTilings


