-- Prove2me | solution 1 for ContinuousRectangleTilings.nativeLandingRooms_exterior_connected
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:58:02.342743+00:00
-- url     : https://prove2.me/submissions/470c1e48-58a8-414e-8660-db9c62cbe8da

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Nested straight network corridors

The inner corridor retains both literal normal endpoints. Its two
transverse strips have aligned margins, giving eight shell cells.
At a matching room face the annular cross-section attaches to the
room's retained edge and corner cells, and the inner corridor meets
the removed centre arm.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}



theorem valid_iff (G : StraightCorridorShell outer core axis g) (hg : 0 < g) (c : AnnularRoomIndex) :
    AnnularGridValid outer core c ↔ c axis = none ∧ c ≠ fun _ => none := by
  constructor
  · intro h
    have hW := h.1 axis
    change (annularGridInterval outer core axis (c axis)).1 <
      (annularGridInterval outer core axis (c axis)).2 at hW
    refine ⟨?_, ?_⟩
    · cases hc : c axis with
      | none => rfl
      | some b =>
        cases b <;> simp [hc, annularGridInterval, G.lower_end, G.upper_end] at hW
    · obtain ⟨j, hj⟩ := h.2
      exact fun he => hj (congrFun he j)
  · rintro ⟨haxis, hn⟩
    refine ⟨fun j => ?_, ?_⟩
    · change (annularGridInterval outer core j (c j)).1 < (annularGridInterval outer core j (c j)).2
      by_cases hj : j = axis
      · subst j
        rw [haxis]
        change core.lower axis < core.upper axis
        rw [G.lower_end, G.upper_end]
        have h := G.length
        omega
      · have h := G.transverse j hj (c j)
        omega
    · by_contra! h
      exact hn (funext h)

theorem choices_card (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    (annularGridChoices outer core).card = 8 := by
  classical
  let S (i : Fin 3) : Finset AnnularRoomIndex :=
    Finset.univ.filter (fun c => c i = none ∧ c ≠ fun _ => none)
  have hS : annularGridChoices outer core = S axis := by
    ext c
    simp only [mem_annularGridChoices, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.valid_iff hg c
  rw [hS]
  have hCount (i : Fin 3) : (S i).card = 8 := by
    fin_cases i <;> decide
  exact hCount axis

theorem cell_width (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (c : ↥(annularGridChoices outer core)) (j : Fin 3) :
    g ≤ (annularGridCell outer core c.val).upper j - (annularGridCell outer core c.val).lower j := by
  change g ≤ (annularGridInterval outer core j (c.val j)).2 - (annularGridInterval outer core j (c.val j)).1
  by_cases hj : j = axis
  · subst j
    have h := (G.valid_iff hg c.val).mp ((mem_annularGridChoices outer core c.val).mp c.property)
    rw [h.1]
    simpa only [annularGridInterval, G.lower_end, G.upper_end] using G.length
  · exact G.transverse j hj (c.val j)

/-- The exact eight-cell shell wraps both transverse directions. -/
theorem connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (a b : AnnularRoomIndex) (ha : a ∈ annularGridChoices outer core)
    (hb : b ∈ annularGridChoices outer core) :
    Relation.ReflTransGen (AnnularGridAdjacent outer core) a b := by
  have hInner (j : Fin 3) : core.lower j < core.upper j := by
    by_cases hj : j = axis
    · subst j
      rw [G.lower_end, G.upper_end]
      have h := G.length
      omega
    · have h := G.transverse j hj none
      simp only [annularGridInterval] at h
      omega
  have hWide (j : Fin 3) (hj : j ≠ axis) :
      (annularGridInterval outer core j (some false)).1 <
        (annularGridInterval outer core j (some false)).2 := by
    have h := G.transverse j hj (some false)
    omega
  exact annularGrid_connected hInner (axis.succAbove (0 : Fin 2)) (axis.succAbove (1 : Fin 2))
    (fun h => (show (0 : Fin 2) ≠ 1 by decide) (Fin.succAbove_right_injective h))
    false false (hWide _ (Fin.succAbove_ne axis _)) (hWide _ (Fin.succAbove_ne axis _))
    a b ((mem_annularGridChoices outer core a).mp ha) ((mem_annularGridChoices outer core b).mp hb)

theorem adjacent_fatFace (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {a b : AnnularRoomIndex} (h : AnnularGridAdjacent outer core a b) :
    FatRectangularFaceAdjacent g (annularGridCell outer core a) (annularGridCell outer core b) := by
  obtain ⟨i, hi, hT⟩ := annularGridAdjacent_share_face h
  have ha := (mem_annularGridChoices outer core a).mpr h.1
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨hL, hU⟩ := hT j hj
  rw [← hL, ← hU, min_self, max_self]
  exact G.cell_width hg ⟨a, ha⟩ j

end StraightCorridorShell







namespace CorridorRoomProfile

variable {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}







end CorridorRoomProfile









namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

private theorem index_path {a b : AnnularRoomIndex}
    (h : Relation.ReflTransGen (AnnularGridAdjacent outer core) a b) :
    ∀ (ha : a ∈ annularGridChoices outer core) (hb : b ∈ annularGridChoices outer core),
      Relation.ReflTransGen (fun (u v : ↥(annularGridChoices outer core)) => AnnularGridAdjacent outer core u.val v.val)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl =>
    intro _ _
    exact .refl
  | tail _ hE ih =>
    intro ha _
    exact (ih ha ((mem_annularGridChoices outer core _).mpr hE.1)).tail hE

theorem subtype_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    (c e : ↥(annularGridChoices outer core)) :
    Relation.ReflTransGen (fun (u v : ↥(annularGridChoices outer core)) =>
      FatRectangularFaceAdjacent g (annularGridCell outer core u.val) (annularGridCell outer core v.val)) c e :=
  (index_path (G.connected hg c.val e.val c.property e.property) c.property e.property).mono
    (fun _ _ h => G.adjacent_fatFace hg h)



end StraightCorridorShell































end ContinuousRectangleTilings

end

/-!
# Exterior detours for finite protected networks

A connected collar containing all exposed neighbours of a removed
piece preserves connectivity. For a straight corridor this collar is
the actual eight-box annulus. Its only uncovered exit sites lie
in the two literal end windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings















private theorem literalFace_neighbours_of_ordered {g : ℤ} {A B : HalfOpenLatticeBox 3}
    (hg : 0 < g) (i : Fin 3) (hface : A.upper i = B.lower i)
    (hA : A.lower i < A.upper i) (hB : B.lower i < B.upper i)
    (hw : ∀ j ≠ i, g ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)) :
    ∃ p ∈ A.cells, ∃ q ∈ B.cells, WireGridAdjacent p q := by
  let v : Site 3 := fun j => max (A.lower j) (B.lower j)
  let p := Function.update v i (A.upper i - 1)
  let q := Function.update v i (B.lower i)
  have hT (j : Fin 3) (hj : j ≠ i) :
      v j < A.upper j ∧ v j < B.upper j := by
    have h := hw j hj
    change g ≤ min (A.upper j) (B.upper j) - v j at h
    have hmid : v j < min (A.upper j) (B.upper j) := by omega
    exact ⟨lt_of_lt_of_le hmid (min_le_left _ _), lt_of_lt_of_le hmid (min_le_right _ _)⟩
  refine ⟨p, ?_, q, ?_, ⟨i, Or.inl (by simp [p, q, hface]), fun j hj => ?_⟩⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [p, Function.update_self]
      omega
    · simpa only [p, Function.update_of_ne hj] using
        And.intro (le_max_left (A.lower j) (B.lower j)) (hT j hj).1
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [q, Function.update_self] using And.intro (le_refl (B.lower i)) hB
    · simpa only [q, Function.update_of_ne hj] using
        And.intro (le_max_right (A.lower j) (B.lower j)) (hT j hj).2
  · simp only [p, q, Function.update_of_ne hj]

theorem FatRectangularFaceAdjacent.exists_literalNeighbours {g : ℤ} {A B : HalfOpenLatticeBox 3}
    (h : FatRectangularFaceAdjacent g A B) (hg : 0 < g)
    (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j) :
    ∃ p ∈ A.cells, ∃ q ∈ B.cells, WireGridAdjacent p q := by
  obtain ⟨i, ha | hb, hw⟩ := h
  · exact literalFace_neighbours_of_ordered hg i ha (hA i) (hB i) hw
  · have hw' (j : Fin 3) (hj : j ≠ i) :=
      (show g ≤ min (B.upper j) (A.upper j) - max (B.lower j) (A.lower j) by
        simpa only [min_comm, max_comm] using hw j hj)
    obtain ⟨q, hq, p, hp, hadj⟩ := literalFace_neighbours_of_ordered hg i hb (hB i) (hA i) hw'
    exact ⟨p, hp, q, hq, hadj.symm⟩

theorem facePath_of_fatBoxPath {I : Type*} (cell : I → HalfOpenLatticeBox 3)
    {g : ℤ} (hg : 0 < g) (hWidth : ∀ i j, (cell i).lower j < (cell i).upper j)
    {a b : I} (hpath : Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent g (cell i) (cell j)) a b)
    {p q : Site 3} (hp : p ∈ (cell a).cells) (hq : q ∈ (cell b).cells) :
    RegionPath WireGridAdjacent (⋃ i, (cell i).cells) p q := by
  have hsub (i : I) : (cell i).cells ⊆ ⋃ j, (cell j).cells := fun _ h => Set.mem_iUnion.mpr ⟨i, h⟩
  induction hpath generalizing q with
  | refl => exact regionPath_mono ((cell a).facePathConnected hp hq) (hsub a)
  | @tail u v _ hEdge ih =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hEdge.exists_literalNeighbours hg (hWidth u) (hWidth v)
    exact ((ih hx).tail ⟨hsub u hx, hsub v hy, hxy⟩).trans
      (regionPath_mono ((cell v).facePathConnected hy hq) (hsub v))

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

theorem lateralCollar_eq_iUnion (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    outer.cells \ core.cells = ⋃ c : ↥(annularGridChoices outer core), (annularGridCell outer core c.val).cells := by
  ext p
  have hcover := annularGridCells_cover (G.nested hg)
  constructor
  · intro h
    have hp : p ∈ outer.finsetCells \ core.finsetCells := Finset.mem_sdiff.mpr
      ⟨(outer.mem_finsetCells_iff p).mpr h.1, fun hc => h.2 ((core.mem_finsetCells_iff p).mp hc)⟩
    rw [← hcover] at hp
    obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ((annularGridCell outer core c).mem_finsetCells_iff p).mp hp⟩
  · intro h
    obtain ⟨c, hp⟩ := Set.mem_iUnion.mp h
    have hp' : p ∈ outer.finsetCells \ core.finsetCells := hcover ▸ Finset.mem_biUnion.mpr
      ⟨c.val, c.property, ((annularGridCell outer core c.val).mem_finsetCells_iff p).mpr hp⟩
    exact ⟨(outer.mem_finsetCells_iff p).mp (Finset.mem_sdiff.mp hp').1,
      fun hp'' => (Finset.mem_sdiff.mp hp').2 ((core.mem_finsetCells_iff p).mpr hp'')⟩

theorem lateralCollar_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    RegionPathConnected WireGridAdjacent (outer.cells \ core.cells) := by
  rw [G.lateralCollar_eq_iUnion hg.le]
  intro p q hp hq
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hq
  exact facePath_of_fatBoxPath _ hg (fun c j => by have h := G.cell_width hg c j; omega)
    (G.subtype_connected hg a b) ha hb

theorem lateralCollar_nonempty (G : StraightCorridorShell outer core axis g) (hg : 0 < g) :
    (outer.cells \ core.cells).Nonempty := by
  rw [G.lateralCollar_eq_iUnion hg.le]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (annularGridChoices outer core).card by
    rw [G.choices_card hg]
    decide)
  let r := annularGridCell outer core c
  refine ⟨r.lower, Set.mem_iUnion.mpr ⟨⟨c, hc⟩, fun j => ⟨le_rfl, ?_⟩⟩⟩
  have hj := G.cell_width hg ⟨c, hc⟩ j
  change r.lower j < r.upper j
  change g ≤ r.upper j - r.lower j at hj
  omega



theorem neighbour_mem_collar_or_end (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {x y : Site 3} (hx : x ∉ core.cells) (hy : y ∈ core.cells) (hxy : WireGridAdjacent x y) :
    x ∈ outer.cells \ core.cells ∨ x ∈ endSites outer core axis := by
  obtain ⟨i, hi, ht⟩ := hxy
  by_cases hxo : x ∈ outer.cells
  · exact Or.inl ⟨hxo, hx⟩
  · have hyOuter : y ∈ outer.cells := by
      intro j
      obtain ⟨hlo, _, hhi⟩ := G.nested hg.le j
      exact ⟨hlo.trans (hy j).1, lt_of_lt_of_le (hy j).2 hhi⟩
    have hFail : ¬ (outer.lower i ≤ x i ∧ x i < outer.upper i) := by
      intro hI
      apply hxo
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hI
      · simpa only [ht j hj] using hyOuter j
    have heq : i = axis := by
      by_contra hne
      have hlo := G.transverse i hne (some false)
      have hhi := G.transverse i hne (some true)
      simp only [annularGridInterval] at hlo hhi
      have h := hy i
      rcases hi with hi | hi <;> exact hFail ⟨by omega, by omega⟩
    subst i
    right
    refine ⟨?_, fun j hj => by simpa only [ht j hj] using hy j⟩
    have h := hyOuter axis
    rcases hi with hi | hi <;> omega

/-- Remove an actual interior tube whose touching end sites are already
unavailable. All detours remain in its literal eight-box lateral collar. -/
theorem ambient_sdiff_core_connected (G : StraightCorridorShell outer core axis g) (hg : 0 < g)
    {ambient : Set (Site 3)} (hambient : RegionPathConnected WireGridAdjacent ambient)
    (hLateral : outer.cells \ core.cells ⊆ ambient)
    (hEnd : Disjoint ambient (endSites outer core axis)) :
    RegionPathConnected WireGridAdjacent (ambient \ core.cells) := by
  apply regionPathConnected_sdiff_of_collar (fun _ _ h => h.symm) hambient
    (G.lateralCollar_connected hg) (G.lateralCollar_nonempty hg)
    (fun _ h => ⟨hLateral h, h.2⟩)
  intro x y hx _ hy hxy
  exact (G.neighbour_mem_collar_or_end hg hx.2 hy hxy).resolve_right
    (fun he => Set.disjoint_left.mp hEnd hx.1 he)

theorem ambient_sdiff_finite_cores_connected {E : Type*} (S : Finset E)
    (outer core : E → HalfOpenLatticeBox 3) (axis : E → Fin 3) (g : E → ℤ)
    (G : ∀ e ∈ S, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ S, 0 < g e) {ambient : Set (Site 3)}
    (hAmbient : RegionPathConnected WireGridAdjacent ambient)
    (hLateral : ∀ e ∈ S, (outer e).cells \ (core e).cells ⊆ ambient)
    (hEnd : ∀ e ∈ S, Disjoint ambient (endSites (outer e) (core e) (axis e)))
    (hSeparation : ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
      Disjoint ((outer e).cells \ (core e).cells) (core f).cells) :
    RegionPathConnected WireGridAdjacent (ambient \ {u | ∃ e ∈ S, u ∈ (core e).cells}) := by
  classical
  have hpass (J : Finset E) (hJ : J ⊆ S) :
      RegionPathConnected WireGridAdjacent (ambient \ {u | ∃ e ∈ J, u ∈ (core e).cells}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hAmbient
    | @insert e J he ih =>
      have heS := hJ (Finset.mem_insert_self e J)
      have hJS : J ⊆ S := fun _ hf => hJ (Finset.mem_insert_of_mem hf)
      have hEq : ambient \ {u | ∃ f ∈ insert e J, u ∈ (core f).cells} =
          (ambient \ {u | ∃ f ∈ J, u ∈ (core f).cells}) \ (core e).cells := by
        ext u
        simp only [Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hn⟩
          exact ⟨⟨ha, fun ⟨f, hf, hu⟩ => hn ⟨f, Or.inr hf, hu⟩⟩,
            fun hu => hn ⟨e, Or.inl rfl, hu⟩⟩
        · rintro ⟨⟨ha, hn⟩, hu⟩
          refine ⟨ha, ?_⟩
          rintro ⟨f, rfl | hf, hfu⟩
          · exact hu hfu
          · exact hn ⟨f, hf, hfu⟩
      rw [hEq]
      apply (G e heS).ambient_sdiff_core_connected (hg e heS) (ih hJS) ?_
        ((hEnd e heS).mono_left (fun _ h => h.1))
      intro u hu
      refine ⟨hLateral e heS hu, ?_⟩
      rintro ⟨f, hf, hfu⟩
      have hef : e ≠ f := fun h => he (h.symm ▸ hf)
      exact Set.disjoint_left.mp (hSeparation e heS f (hJS hf) hef) hu hfu
  exact hpass S (Finset.Subset.refl _)

end StraightCorridorShell

end ContinuousRectangleTilings

end

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray







theorem gridRoom_interval_ediv (T : ℕ) (hT : 0 < T) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hx : (placedGridRoom T p).lower j ≤ x ∧ x < (placedGridRoom T p).upper j) :
    x / gridPitch T = p j := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have hlo : p j ≤ x / gridPitch T := (Int.le_ediv_iff_mul_le hp).mpr hx.1
  have hhi : x / gridPitch T < p j + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by
    rw [add_mul, one_mul]
    have hh := hx.2
    change x < p j * gridPitch T + 3 * (T : ℤ) at hh
    dsimp only [gridPitch] at *
    omega)
  omega



namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)



end PrivateCohortComb









namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}



















end StackedPhysicalExit











end ContinuousRectangleTilings

end

/-! Literal upright core deliveries attached to the selected far rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton













theorem nativeDeliveryCollar_nested (A : HalfOpenLatticeBox 3) (T : ℕ) (p : Site 3) (reflected : Bool)
    (hRoom : (placedGridRoom T p).IsNestedIn A) :
    (nativeDeliveryCollar A T p reflected).IsNestedIn A := by
  intro j
  have h := hRoom j
  by_cases hj : j = 2
  · subst j
    cases reflected <;>
      simp [nativeDeliveryCollar, nativeDeliveryEnd, HalfOpenLatticeBox.axisSlab] <;> omega
  · simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h

theorem nativeDeliveryCollar_index {A : HalfOpenLatticeBox 3} {T : ℕ} (hT : 0 < T)
    {p : Site 3} {reflected : Bool} {x : Site 3}
    (hx : x ∈ (nativeDeliveryCollar A T p reflected).cells) :
    ∀ j ≠ (2 : Fin 3), x j / gridPitch T = p j := by
  intro j hj
  apply gridRoom_interval_ediv T hT p j (x j)
  simpa [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hx j











end ContinuousRectangleTilings

end

/-! Widen the actual native core after its fixed-aperture departure. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedRodExterior















/-- Box collars can also be removed inside an already punctured
ambient. Every new collar is computed from the actual box endpoints. -/
theorem ProjectedRodExterior.connected_exterior_relative {ι : Type*}
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (R : ι → HalfOpenLatticeBox 3)
    (U : Set (Site 3)) (hConn : RegionPathConnected WireGridAdjacent U)
    (hSub : U ⊆ B.cells)
    (hNest : ∀ i ∈ I, (R i).IsNestedIn B)
    (hPos : ∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j)
    (hNS : ∀ i ∈ I, NonspanningTwo B (R i))
    (hSafe : ∀ i ∈ I, (collarOuter B (R i)).cells \ (R i).cells ⊆ U)
    (hSep : (I : Set ι).Pairwise fun a b => (R a).SeparatedBy (R b) 1) :
    RegionPathConnected WireGridAdjacent (U \ {x | ∃ i ∈ I, x ∈ (R i).cells}) := by
  let collar (i : ι) := (collarOuter B (R i)).cells \ (R i).cells
  apply regionPathConnected_remove_nodes_with_collars (fun _ _ h => h.symm) I
    (fun i => (R i).cells) collar hConn
    (fun i hi => collar_connected B (R i) (hNest i hi) (hPos i hi) (hNS i hi))
    (fun i hi => collar_nonempty B (R i) (hNest i hi) (hPos i hi) (hNS i hi))
  · intro i hi x hx
    refine ⟨hSafe i hi hx, ?_⟩
    rintro ⟨j, hj, hJ⟩
    by_cases he : i = j
    · exact hx.2 (he ▸ hJ)
    · obtain ⟨k, hk | hk⟩ := hSep hi hj he
      · have hB := hx.1 k
        have hR := hJ k
        change _ ∧ x k < min (B.upper k) ((R i).upper k + 1) at hB
        have h := min_le_right (B.upper k) ((R i).upper k + 1)
        omega
      · have hB := hx.1 k
        have hR := hJ k
        change max (B.lower k) ((R i).lower k - 1) ≤ x k ∧ _ at hB
        have h := le_max_right (B.lower k) ((R i).lower k - 1)
        omega
  · intro i hi x y hx hy hY hAdj
    refine ⟨?_, hx.2⟩
    obtain ⟨axis, hops, hEq⟩ := hAdj
    intro j
    have hxB := hSub hx.1 j
    have hyR := hY j
    have hb : (R i).lower j - 1 ≤ x j ∧ x j < (R i).upper j + 1 := by
      by_cases hj : j = axis
      · subst j
        rcases hops with h | h <;> omega
      · rw [hEq j hj]
        omega
    exact ⟨max_le hxB.1 hb.1, lt_min hxB.2 hb.2⟩

/-- Insert broad rooms after the original thin native track, then
connect the original room to its own broad room with a private narrow
delivery. This preserves connectivity of the exact remaining exterior. -/
theorem nativeLandingRooms_exterior_connected_p2mProof_8550a06f16bb {I : Type*}
    (S : Finset I) (A : HalfOpenLatticeBox 3) (T wing : ℕ) (reflected : Bool) (cut : ℤ) (p : I → Site 3)
    (old : Set (Site 3)) (hT : 0 < T)
    (hInitial : RegionPathConnected WireGridAdjacent (A.cells \ old))
    (hOldBand : ∀ x ∈ old, if reflected then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hCut : A.lower 2 < cut ∧ cut < A.upper 2)
    (hA : ∀ j, A.lower j ≤ A.upper j)
    (hSide : ∀ t ∈ S, ∀ j ≠ (2 : Fin 3),
      A.lower j < (nativeLandingRoom A T wing (p t) reflected cut).lower j ∧
      (nativeLandingRoom A T wing (p t) reflected cut).upper j < A.upper j)
    (hPair : (S : Set I).Pairwise fun t u =>
      (nativeLandingRoom A T wing (p t) reflected cut).SeparatedBy
        (nativeLandingRoom A T wing (p u) reflected cut) 1)
    (hRoom : ∀ t ∈ S, (placedGridRoom T (p t)).IsNestedIn (nativeBeforeLanding A reflected cut))
    (hDepth : ∀ t ∈ S, (T : ℤ) ≤ (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).2 -
      (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).1)
    (hOwn : ∀ t ∈ S, (placedGridRoom T (p t)).cells ⊆ old)
    (hOldSafe : ∀ t ∈ S, Disjoint (nativeDeliveryCollar (nativeBeforeLanding A reflected cut) T (p t) reflected).cells old)
    (hPrivate : (S : Set I).Pairwise fun t u => ∃ j ≠ (2 : Fin 3), p t j ≠ p u j) :
    let before := nativeBeforeLanding A reflected cut
    RegionPathConnected WireGridAdjacent
      ((A.cells \ old) \ {x | ∃ t ∈ S, x ∈ (nativeLandingRoom A T wing (p t) reflected cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (p t) reflected).cells}) := by
  intro before
  let W (t : I) := nativeLandingRoom A T wing (p t) reflected cut
  let R (t : I) := placedGridRoom T (p t)
  let B (t : I) := nativeDeliveryCollar before T (p t) reflected
  let C (t : I) := nativeDeliveryColumn before T (p t) reflected
  have hT' : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
  have hw (t : I) (j : Fin 3) : (W t).lower j < (W t).upper j := by
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] <;> omega
    · have ht := nativeLandingRoom_tangent_width A T wing (p t) reflected cut j hj
      change (W t).upper j - (W t).lower j = _ at ht
      omega
  have hWNest (t : I) (ht : t ∈ S) : (W t).IsNestedIn A := by
    intro j
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] <;> omega
    · have hs := hSide t ht j hj
      exact ⟨hs.1.le, (hw t j).le, hs.2.le⟩
  have hNS (t : I) (ht : t ∈ S) : NonspanningTwo A (W t) :=
    ⟨0, 1, by decide, Or.inl (hSide t ht 0 (by decide)).1, Or.inl (hSide t ht 1 (by decide)).1⟩
  have hSafe (t : I) (ht : t ∈ S) :
      (collarOuter A (W t)).cells \ (W t).cells ⊆ A.cells \ old := by
    intro x hx
    have hn := (nested_collar A (W t) (hWNest t ht)).2
    refine ⟨fun j => ⟨(hn j).1.trans (hx.1 j).1, (hx.1 j).2.trans_le (hn j).2.2⟩, ?_⟩
    intro ho
    have h := hOldBand x ho
    have hxL := (le_max_right (A.lower 2) ((W t).lower 2 - 1)).trans (hx.1 2).1
    have hxU := (hx.1 2).2.trans_le (min_le_right (A.upper 2) ((W t).upper 2 + 1))
    cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] at h hxL hxU <;> omega
  let U := (A.cells \ old) \ {x | ∃ t ∈ S, x ∈ (W t).cells}
  have hConn : RegionPathConnected WireGridAdjacent U :=
    ProjectedRodExterior.connected_exterior_relative S A W (A.cells \ old) hInitial
      Set.diff_subset hWNest (fun t _ => hw t) hNS hSafe hPair
  have hBefore : before.IsNestedIn A := by
    intro j
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab] <;> omega
    · have hA := hA j
      simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, hA]
  have hShell (t : I) (ht : t ∈ S) : StraightCorridorShell (B t) (C t) 2 (T : ℤ) := by
    refine ⟨rfl, rfl, hDepth t ht, ?_⟩
    intro j hj c
    have h := room_margins T (p t) j c
    cases c with
    | none => simpa [B, C, nativeDeliveryCollar, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, annularGridInterval] using h
    | some b => cases b <;> simpa [B, C, nativeDeliveryCollar, nativeDeliveryColumn,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h
  have hLateral (t : I) (ht : t ∈ S) : (B t).cells \ (C t).cells ⊆ U := by
    intro x hx
    have hn := nativeDeliveryCollar_nested before T (p t) reflected (hRoom t ht)
    have hBt : x ∈ before.cells := fun j => ⟨(hn j).1.trans (hx.1 j).1, (hx.1 j).2.trans_le (hn j).2.2⟩
    have hA : x ∈ A.cells := fun j =>
      ⟨(hBefore j).1.trans (hBt j).1, (hBt j).2.trans_le (hBefore j).2.2⟩
    refine ⟨⟨hA, fun ho => Set.disjoint_left.mp (hOldSafe t ht) hx.1 ho⟩, ?_⟩
    rintro ⟨u, _, hu⟩
    have h₁ := hBt 2
    have h₂ := hu 2
    cases reflected <;> simp [W, before, nativeBeforeLanding, nativeLandingRoom,
      HalfOpenLatticeBox.axisSlab] at h₁ h₂ <;> omega
  have hEnd (t : I) (ht : t ∈ S) : Disjoint U (StraightCorridorShell.endSites (B t) (C t) 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hyZ : x 2 = (B t).lower 2 - 1 ∨ x 2 = (B t).upper 2 := hy.1
    have hCross (j : Fin 3) (hj : j ≠ 2) :
        (placedGridCore T (p t)).lower j ≤ x j ∧ x j < (placedGridCore T (p t)).upper j := by
      simpa [C, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hy.2 j hj
    have hZ : ((R t).lower 2 ≤ x 2 ∧ x 2 < (R t).upper 2) ∨
        ((W t).lower 2 ≤ x 2 ∧ x 2 < (W t).upper 2) := by
      have hr : (placedGridRoom T (p t)).upper 2 - (placedGridRoom T (p t)).lower 2 = 3 * (T : ℤ) := by
        simp [placedGridRoom]
      cases reflected <;> simp [B, R, W, before, nativeBeforeLanding,
        nativeDeliveryCollar, nativeDeliveryEnd, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] at hyZ ⊢ <;> omega
    rcases hZ with hz | hz
    · apply hx.1.2
      apply hOwn t ht
      intro j
      by_cases hj : j = 2
      · simpa only [hj] using hz
      · have h := hCross j hj
        simp only [placedGridRoom]
        simp only [placedGridCore] at h
        omega
    · apply hx.2
      refine ⟨t, ht, fun j => ?_⟩
      by_cases hj : j = 2
      · simpa only [hj] using hz
      · have h := hCross j hj
        simp only [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        omega
  have hSep (t : I) (ht : t ∈ S) (u : I) (hu : u ∈ S) (hne : t ≠ u) :
      Disjoint ((B t).cells \ (C t).cells) (C u).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hDiff⟩ := hPrivate ht hu hne
    have hSub := (hShell u hu).nested hT'.le
    have hyB : x ∈ (B u).cells := fun k => ⟨(hSub k).1.trans (hy k).1, (hy k).2.trans_le (hSub k).2.2⟩
    exact hDiff ((nativeDeliveryCollar_index hT hx.1 j hj).symm.trans
      (nativeDeliveryCollar_index hT hyB j hj))
  have hResult := StraightCorridorShell.ambient_sdiff_finite_cores_connected S B C (fun _ => 2)
    (fun _ => (T : ℤ)) hShell (fun _ _ => hT') hConn hLateral hEnd hSep
  convert hResult using 1
  ext x
  simp only [U, W, C, Set.mem_diff, Set.mem_setOf_eq]
  aesop

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.nativeLandingRooms_exterior_connected_p2mProof_8550a06f16bb := @ContinuousRectangleTilings.nativeLandingRooms_exterior_connected_p2mProof_8550a06f16bb
