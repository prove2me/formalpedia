-- Prove2me | solution 1 for ContinuousRectangleTilings.hasContinuousTiling_of_residual_fillings
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:50:10.394965+00:00
-- url     : https://prove2.me/submissions/e4596427-be69-4950-99de-8485dc4e6402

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
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Assembly of prescribed and locally filled tiles

Choose a finite tiling from the region in coordinates relative to its chart.
Using the same choice for equal normalized regions makes the resulting
assignment equivariant.
-/

set_option autoImplicit false
open scoped Topology

namespace ContinuousRectangleTilings

variable {d : ℕ} {P : Finset (Box d)}

namespace AnchoredBox





theorem translate_add (A : AnchoredBox P) (g a : Site d) :
    (A.translate a).translate g = A.translate (g + a) := by
  cases A
  simp [translate, add_assoc]

private theorem offsetVector_injective (R : Box d) :
    Function.Injective (@offsetVector d R) := by
  intro a b h
  funext i
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun h i)



theorem anchor_add_label_offset (A : AnchoredBox P) (u : Site d) (hu : u ∈ A.cells) :
    A.anchor + offsetVector (A.label u hu).offset = u :=
  ((A.mem_cells_iff u).mp hu).choose_spec

theorem label_of_anchor_add_offset (A : AnchoredBox P) (o : Offset A.tile.val)
    (u : Site d) (h : u ∈ A.cells) (ho : A.anchor + offsetVector o = u) :
    A.label u h = ⟨A.tile, o⟩ := by
  have h' := (A.anchor_add_label_offset u h).trans ho.symm
  exact congrArg (TileLabel.mk A.tile)
    ((offsetVector_injective A.tile.val) (add_left_cancel h'))

theorem label_translate (A : AnchoredBox P) (g u : Site d) (hu : u ∈ A.cells)
    (h : g + u ∈ (A.translate g).cells) : (A.translate g).label (g + u) h = A.label u hu := by
  let o := (A.label u hu).offset
  have h0 : A.anchor + offsetVector o = u := A.anchor_add_label_offset u hu
  have h1 : (A.translate g).anchor + offsetVector o = g + u := by
    change g + A.anchor + offsetVector o = g + u
    rw [add_assoc, h0]
  exact (A.translate g).label_of_anchor_add_offset o (g + u) h h1

end AnchoredBox

open scoped BigOperators



/-- A coherent locally constant assignment of anchored boxes to sites gives
the required continuous equivariant type-and-offset tiling. -/
theorem hasContinuousTiling_of_anchored_assignment
    (A : FreeBinaryShift d → Site d → AnchoredBox P)
    (hcontains : ∀ x u, u ∈ (A x u).cells)
    (hagrees : ∀ x u v, v ∈ (A x u).cells → A x v = A x u)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, A y u = A x u)
    (hshift : ∀ g x u, A (shiftFree g x) (g + u) = (A x u).translate g) :
    HasContinuousTiling P := by
  let label (x : FreeBinaryShift d) (u : Site d) := (A x u).label u (hcontains x u)
  have hlegal (x : FreeBinaryShift d) : IsTiling (label x) := by
    intro u o
    change label x (u - offsetVector (label x u).offset + offsetVector o) =
      ⟨(A x u).tile, o⟩
    have ha : u - offsetVector (label x u).offset = (A x u).anchor := by
      have he := (A x u).anchor_add_label_offset u (hcontains x u)
      change (A x u).anchor + offsetVector (label x u).offset = u at he
      exact (eq_sub_iff_add_eq.mpr he).symm
    rw [ha]
    let v := (A x u).anchor + offsetVector o
    have hv : v ∈ (A x u).cells := ⟨o, rfl⟩
    have hAv := hagrees x u v hv
    change (A x v).label v (hcontains x v) = ⟨(A x u).tile, o⟩
    have he (C : AnchoredBox P) (hC : v ∈ C.cells) (heq : C = A x u) :
        C.label v hC = ⟨(A x u).tile, o⟩ := by
      subst C
      exact (A x u).label_of_anchor_add_offset o v hv rfl
    exact he (A x v) (hcontains x v) hAv
  let f (x : FreeBinaryShift d) : TilingSpace P := ⟨label x, hlegal x⟩
  refine ⟨f, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro u
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := label x u)).congr
    filter_upwards [hlocal x u] with y hy
    have he (C : AnchoredBox P) (hC : u ∈ C.cells) (heq : C = A x u) :
        C.label u hC = label x u := by
      subst C
      rfl
    exact (he (A y u) (hcontains y u) hy).symm
  · intro g x
    apply Subtype.ext
    funext w
    let u := w - g
    have hw : g + u = w := by dsimp [u]; abel
    change label (shiftFree g x) w = label x u
    rw [← hw]
    change (A (shiftFree g x) (g + u)).label (g + u) (hcontains _ _) =
      (A x u).label u (hcontains _ _)
    have he (C : AnchoredBox P) (hC : g + u ∈ C.cells) (heq : C = (A x u).translate g) :
        C.label (g + u) hC = (A x u).label u (hcontains x u) := by
      subst C
      exact (A x u).label_translate g u (hcontains x u) hC
    exact he _ _ (hshift g x u)

namespace FiniteRegionTiling





theorem regionTile_spec {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {u : Site d} (hu : u ∈ U) :
    ∃ A ∈ h.choose, u ∈ A.finsetCells ∧ regionTile (P := P) U u = some A := by
  let ⟨hA, huA⟩ := (exists_covering_tile h hu).choose_spec
  refine ⟨(exists_covering_tile h hu).choose, hA, huA, ?_⟩
  classical
  simp only [regionTile, dif_pos (show FiniteRegionTiling P U ∧ u ∈ U from ⟨h, hu⟩)]

private theorem covering_tile_subset {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {A : AnchoredBox P} (hA : A ∈ h.choose) : A.finsetCells ⊆ U := by
  intro u hu
  rw [← h.choose_spec.2]
  exact Finset.mem_biUnion.mpr ⟨A, hA, hu⟩

theorem regionTile_agrees {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {A : AnchoredBox P} (hA : A ∈ h.choose) {v : Site d} (hv : v ∈ A.cells) :
    regionTile (P := P) U v = some A := by
  have hv' := (A.mem_finsetCells_iff v).mpr hv
  obtain ⟨B, hB, hvB, he⟩ := regionTile_spec h (covering_tile_subset h hA hv')
  have hab : A = B := by
    by_contra hne
    exact Finset.disjoint_left.mp (h.choose_spec.1 hA hB hne) hv' hvB
  simpa only [← hab] using he

end FiniteRegionTiling

/-- Finish an equivariant local partial tiling by filling its finite
residual regions. For an uncovered site, its chart gives a common origin
and translated region for every site of its residual piece. -/
theorem hasContinuousTiling_of_residual_fillings_p2mProof_0437bd9c2ee9
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (origin : FreeBinaryShift d → Site d → Site d)
    (region : FreeBinaryShift d → Site d → Finset (Site d))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hchart : ∀ x u, prescribed x u = none →
      u - origin x u ∈ region x u ∧
      ∀ v ∈ region x u, prescribed x (origin x u + v) = none ∧
        origin x (origin x u + v) = origin x u ∧ region x (origin x u + v) = region x u)
    (hfill : ∀ x u, prescribed x u = none → FiniteRegionTiling P (region x u))
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u ∧
      origin y u = origin x u ∧ region y u = region x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
        (prescribed x u).map (AnchoredBox.translate g) ∧
      origin (shiftFree g x) (g + u) = g + origin x u ∧
      region (shiftFree g x) (g + u) = region x u) :
    HasContinuousTiling P := by
  classical
  let choice (x : FreeBinaryShift d) (u : Site d) : Option (AnchoredBox P) :=
    match prescribed x u with
    | some A => some A
    | none => (FiniteRegionTiling.regionTile (P := P) (region x u) (u - origin x u)).map
        (AnchoredBox.translate (origin x u))
  have hchoice (x : FreeBinaryShift d) (u : Site d) :
      ∃ A, choice x u = some A ∧ u ∈ A.cells ∧ ∀ v ∈ A.cells, choice x v = some A := by
    cases hp : prescribed x u with
    | some A =>
      obtain ⟨hu, hA⟩ := hprescribed x u A hp
      exact ⟨A, by simp [choice, hp], hu, fun v hv => by simp [choice, hA v hv]⟩
    | none =>
      obtain ⟨hu, hdata⟩ := hchart x u hp
      let hU := hfill x u hp
      obtain ⟨A, hA, huA, hsel⟩ := FiniteRegionTiling.regionTile_spec hU hu
      let a := origin x u
      refine ⟨A.translate a, by simp [choice, hp, hsel, a], ?_, ?_⟩
      · have h0 := (A.mem_translate_iff a (u - a)).mpr
          ((A.mem_finsetCells_iff (u - a)).mp huA)
        rwa [show a + (u - a) = u by abel] at h0
      · intro w hw
        let v := w - a
        have hav : a + v = w := by dsimp [v]; abel
        have hv : v ∈ A.cells := (A.mem_translate_iff a v).mp (hav ▸ hw)
        have hvA := (A.mem_finsetCells_iff v).mpr hv
        have hvU := FiniteRegionTiling.covering_tile_subset hU hA hvA
        obtain ⟨hpre, ho, hr⟩ := hdata v hvU
        rw [hav] at hpre ho hr
        have hsel' := FiniteRegionTiling.regionTile_agrees hU hA hv
        simp only [choice, hpre, hr, ho]
        change (FiniteRegionTiling.regionTile (P := P) (region x u) v).map
          (AnchoredBox.translate a) = some (A.translate a)
        rw [hsel', Option.map_some]
  let A (x : FreeBinaryShift d) (u : Site d) := (hchoice x u).choose
  have hA (x : FreeBinaryShift d) (u : Site d) := (hchoice x u).choose_spec
  refine hasContinuousTiling_of_anchored_assignment A (fun x u => (hA x u).2.1) ?_ ?_ ?_
  · intro x u v hv
    exact Option.some.inj (((hA x v).1).symm.trans ((hA x u).2.2 v hv))
  · intro x u
    filter_upwards [hlocal x u] with y hy
    have he : choice y u = choice x u := by
      simp only [choice, hy.1, hy.2.1, hy.2.2]
    exact Option.some.inj (((hA y u).1).symm.trans (he.trans (hA x u).1))
  · intro g x u
    obtain ⟨hp, ho, hr⟩ := hshift g x u
    have he : choice (shiftFree g x) (g + u) = (choice x u).map (AnchoredBox.translate g) := by
      change _ = _
      simp only [choice, hp, ho, hr, add_sub_add_left_eq_sub]
      cases prescribed x u with
      | some B => rfl
      | none =>
        simp only [Option.map_none, Option.map_map, Function.comp_def, AnchoredBox.translate_add]
    rw [(hA (shiftFree g x) (g + u)).1, (hA x u).1] at he
    exact Option.some.inj he

namespace RegulatedFaceFamily









end RegulatedFaceFamily



end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.hasContinuousTiling_of_residual_fillings_p2mProof_0437bd9c2ee9 := @ContinuousRectangleTilings.hasContinuousTiling_of_residual_fillings_p2mProof_0437bd9c2ee9
