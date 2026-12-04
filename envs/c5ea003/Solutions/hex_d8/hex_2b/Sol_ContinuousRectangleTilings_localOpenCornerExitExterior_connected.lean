-- Prove2me | solution 1 for ContinuousRectangleTilings.localOpenCornerExitExterior_connected
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:18:08.628907+00:00
-- url     : https://prove2.me/submissions/a5ad5bbb-57aa-4804-9fbe-e370db580f8f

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_62.hex_c0.Def_RectangleTilingsNetworkOpenCornerExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Theorems.hex_64.hex_dd.Thm_ContinuousRectangleTilings_OpenCornerDownSet_complement_connected_with_entry_margins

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
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas















end OpenCornerArenas













theorem openCornerArenas_hull_cover (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    let A := openCornerArenas anchor reverse f L
    let H := openCornerHull anchor reverse (openCornerReach f L)
    A.carrier.finsetCells ⊆ H.finsetCells ∧ A.fArena.finsetCells ⊆ H.finsetCells ∧ A.gArena ⊆ H.finsetCells := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  have he : openCornerHull anchor reverse (openCornerReach f L) =
      openCornerRect anchor reverse 0 (L 0) 0 ((L 1 : ℤ) + f 1) 0 (L 2) := by
    unfold openCornerHull openCornerRect
    congr 1
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> simp [openCornerReach]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · intro u hu
    rw [he]
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu ⊢
    omega









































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

/-!
# The exterior at an open-corner physical node

The union of its actual F and G arenas is downward closed in the
oriented positive orthant. Every exterior point can move to the common
far corner within the upward orthant starting at that point.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









theorem mem_openCornerNode (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (u : Site 3) :
    u ∈ openCornerNode anchor reverse f L ↔
      let v := openCornerCoordinate anchor reverse u
      (∀ j, 0 ≤ v j) ∧
      ((v 0 < L 0 ∧ v 1 < f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < (L 1 : ℤ) + f 1 ∧ v 2 < f 2) ∨
        (v 0 < f 0 ∧ v 1 < L 1 ∧ v 2 < L 2)) := by
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  simp [openCornerNode, OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect,
    Fin.forall_fin_succ]
  omega

theorem openCornerNode_downSet (anchor : Site 3) (reverse : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet anchor reverse (openCornerNode anchor reverse f L) := by
  intro p q hp hq hmono
  rw [mem_openCornerNode anchor reverse f L hL] at hp ⊢
  exact ⟨hq, hp.2.imp
    (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
      lt_of_le_of_lt (hmono 2) hp.2.2⟩)
    (fun hp => hp.imp
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩)
      (fun hp => ⟨lt_of_le_of_lt (hmono 0) hp.1, lt_of_le_of_lt (hmono 1) hp.2.1,
        lt_of_le_of_lt (hmono 2) hp.2.2⟩))⟩



end ContinuousRectangleTilings

end

/-! Exceptional local exterior charts with zero, one or two actual native exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings



namespace OpenCornerExteriorMode





private theorem empty_hull_cells (a : Site 3) (s : Fin 3 → Bool) :
    (openCornerHull a s 0).finsetCells = ∅ := by
  ext u
  simp only [openCornerHull, mem_openCornerBox, Finset.notMem_empty, iff_false]
  intro h
  have h0 := h 0
  simp at h0
  omega

theorem nativeObstacle_parked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    parked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_ending (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    ending.nativeObstacle a s f L = (openCornerArenas a s f L).fArena.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

private theorem nativeObstacle_starting_eq_carrier_arm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).carrier.finsetCells ∪
      (openCornerArenas a s f L).gArm.finsetCells := by
  ext u
  simp [nativeObstacle, obstacleBoxes, empty_hull_cells, Fin.exists_fin_succ]

theorem nativeObstacle_startingParked (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) :
    startingParked.nativeObstacle a s f L = (openCornerArenas a s f L).footprint.finsetCells ∪
      (openCornerArenas a s f L).gArena := by
  let A := openCornerArenas a s f L
  have h := openCornerArenas_partitions a s f L hL
  have he : startingParked.nativeObstacle a s f L = A.carrier.finsetCells ∪ A.gArm.finsetCells :=
    nativeObstacle_starting_eq_carrier_arm a s f L
  rw [he, ← h.gArena_split, h.gTerminal_eq]
  ext u
  have hF : u ∈ A.footprint.finsetCells → u ∈ A.carrier.finsetCells := fun hu => h.footprint_inCarrier hu
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem nativeObstacle_both (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) :
    (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = openCornerNode a s f L := by
  ext u
  simp [nativeObstacle, obstacleBoxes, openCornerNode, OpenCornerArenas.gArena, Fin.exists_fin_succ]

private theorem union_downSet (a : Site 3) (s : Fin 3 → Bool) {U V : Set (Site 3)}
    (hU : OpenCornerDownSet a s U) (hV : OpenCornerDownSet a s V) :
    OpenCornerDownSet a s (U ∪ V) := by
  intro p q hp hq hle
  rcases hp with h | h
  · exact Or.inl (hU h hq hle)
  · exact Or.inr (hV h hq hle)

private theorem originBox_downSet (a : Site 3) (s : Fin 3 → Bool) (r : Site 3) :
    OpenCornerDownSet a s ((openCornerBox a s 0 r).finsetCells : Set (Site 3)) := by
  intro p q hp hq hle
  change p ∈ (openCornerBox a s 0 r).finsetCells at hp
  change q ∈ (openCornerBox a s 0 r).finsetCells
  rw [mem_openCornerBox] at hp ⊢
  exact fun j => ⟨hq j, (hle j).trans_lt (hp j).2⟩

private theorem originRect_downSet (a : Site 3) (s : Fin 3 → Bool) (x y z : ℤ) :
    OpenCornerDownSet a s ((openCornerRect a s 0 x 0 y 0 z).finsetCells : Set (Site 3)) := by
  have h : (![0, 0, 0] : Site 3) = 0 := by funext j; fin_cases j <;> rfl
  rw [openCornerRect, h]
  exact originBox_downSet _ _ _

theorem nativeObstacle_downSet (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    OpenCornerDownSet a s (mode.nativeObstacle a s f L : Set (Site 3)) := by
  cases mode
  · rw [nativeObstacle_parked]
    exact originRect_downSet _ _ _ _ _
  · rw [nativeObstacle_ending]
    exact originRect_downSet _ _ _ _ _
  · have h : (startingParked.nativeObstacle a s f L : Set (Site 3)) =
        ((openCornerRect a s 0 (f 0) 0 (L 1) 0 (L 2)).finsetCells : Set (Site 3)) ∪
        ((openCornerRect a s 0 (f 0) 0 ((L 1 : ℤ) + f 1) 0 (f 2)).finsetCells : Set (Site 3)) := by
      ext u
      have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
      rw [nativeObstacle_starting_eq_carrier_arm]
      simp only [Finset.mem_coe, Finset.mem_union, Set.mem_union, openCornerArenas, mem_openCornerRect]
      omega
    rw [h]
    exact union_downSet _ _ (originRect_downSet _ _ _ _ _) (originRect_downSet _ _ _ _ _)
  · rw [nativeObstacle_both]
    exact openCornerNode_downSet a s f L hL

theorem nativeObstacle_subset_full (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j) :
    (mode.nativeObstacle a s f L : Set (Site 3)) ⊆ openCornerNode a s f L := by
  let A := openCornerArenas a s f L
  have hSplit := (openCornerArenas_partitions a s f L hL).fArena_split
  have hFoot : A.footprint.finsetCells ⊆ A.fArena.finsetCells := by
    rw [← hSplit]
    exact Finset.subset_union_left
  have hF : (A.fArena.finsetCells : Set (Site 3)) ⊆ openCornerNode a s f L :=
    fun _ hu => Finset.mem_union_left _ hu
  cases mode
  · rw [nativeObstacle_parked]
    exact fun _ hu => hF (hFoot hu)
  · rw [nativeObstacle_ending]
    exact hF
  · rw [nativeObstacle_startingParked _ _ _ _ hL]
    intro u hu
    exact (Finset.mem_union.mp hu).elim (fun h => hF (hFoot h)) (Finset.mem_union_right _)
  · rw [nativeObstacle_both]





private theorem exit_source_face_mem (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    (hf : ∀ j, 0 < f j) (axis : Fin 3) (hAxis : mode.hasExit axis)
    {u : Site 3} (hcut : openCornerCoordinate a s u axis = (openCornerReach f L axis : ℤ) - 1)
    (hWindow : ∀ j ≠ axis, 0 ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < (f j : ℤ)) :
    u ∈ mode.nativeObstacle a s f L := by
  have hF (h : axis = 0) : u ∈ (openCornerArenas a s f L).fArena.finsetCells := by
    subst axis
    have h1 := hWindow 1 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < L 0 := Int.ofNat_lt.mpr ((hf 0).trans_le (hL 0))
    simp [openCornerReach] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  have hG (h : axis = 1) : u ∈ (openCornerArenas a s f L).gArm.finsetCells := by
    subst axis
    have h0 := hWindow 0 (by decide)
    have h2 := hWindow 2 (by decide)
    have ha : (0 : ℤ) < f 1 := Int.ofNat_lt.mpr (hf 1)
    simp [openCornerReach, Nat.cast_add] at hcut
    simp [openCornerArenas, mem_openCornerRect]
    omega
  cases mode with
  | parked => exact (show False from hAxis).elim
  | ending => rw [nativeObstacle_ending]; exact hF hAxis
  | startingParked =>
    rw [nativeObstacle_starting_eq_carrier_arm]
    exact Finset.mem_union_right _ (hG hAxis)
  | startAndEnd =>
    have h := (show (startAndEnd.nativeObstacle a s f L : Set (Site 3)) = _ from nativeObstacle_both a s f L)
    change u ∈ (startAndEnd.nativeObstacle a s f L : Set (Site 3))
    rw [h]
    rcases (show axis = 0 ∨ axis = 1 from hAxis) with he | he
    · exact Finset.mem_union_left _ (hF he)
    · rw [openCornerNode, ← (openCornerArenas_partitions a s f L hL).gArena_split]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (hG he))

end OpenCornerExteriorMode



private theorem localExitBox_shell (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hi : Site 3) (axis : Fin 3) (q : Fin 3 → ℕ) (T : ℕ) (g : ℤ)
    (hlen : (openCornerReach f L axis : ℤ) + g ≤ hi axis) (hT : g ≤ 3 * (T : ℤ)) :
    StraightCorridorShell (localExitBox a s f L hi axis q T g) (localExitBox a s f L hi axis q T 0) axis g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [localExitBox, openCornerBox]
  · simp [localExitBox, openCornerBox]
  · simp [localExitBox, openCornerBox_width]
    omega
  · intro j hj tag
    cases hs : s j <;> cases tag with
    | none => simp [localExitBox, annularGridInterval, openCornerBox, hs, hj]; omega
    | some b => cases b <;> simp [localExitBox, annularGridInterval, openCornerBox, hs, hj]

private theorem mem_cells_oriented (a : Site 3) (s : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox a s lo hi).cells ↔
      ∀ j, lo j ≤ openCornerCoordinate a s u j ∧ openCornerCoordinate a s u j < hi j :=
  ((openCornerBox a s lo hi).mem_finsetCells_iff u).symm.trans (mem_openCornerBox a s lo hi u)

private theorem nativeObstacle_coordinate_bounds (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (hL : ∀ j, f j ≤ L j)
    {u : Site 3} (hu : u ∈ mode.nativeObstacle a s f L) :
    ∀ j, 0 ≤ openCornerCoordinate a s u j ∧
      openCornerCoordinate a s u j < (openCornerReach f L j : ℤ) := by
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a s f L hL
  have h := mode.nativeObstacle_subset_full a s f L hL hu
  change u ∈ (openCornerArenas a s f L).fArena.finsetCells ∪ (openCornerArenas a s f L).gArena at h
  have hm : u ∈ (openCornerHull a s (openCornerReach f L)).finsetCells :=
    (Finset.mem_union.mp h).elim (fun hu => hF hu) (fun hu => hG hu)
  rw [openCornerHull, mem_openCornerBox] at hm
  exact hm

/-- Cut each native link at an enclosure face and keep its exact inner
stub. The common exterior in this enclosure remains connected after the
native station and every such protected stub are removed. -/
theorem localOpenCornerExitExterior_connected_p2mProof_2886b47483f1 (mode : OpenCornerExteriorMode)
    (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (T : ℕ) (g : ℤ)
    (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) (hf : ∀ j, 0 < f j) (hg : 0 < g) (hT : g ≤ 3 * (T : ℤ))
    (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) + g ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, g ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + g ≤ (f j : ℤ)) :
    let core := fun i => localExitBox a s f L hi i (q i) T 0
    RegionPathConnected WireGridAdjacent
      ((openCornerBox a s lo hi).cells \
        ((mode.nativeObstacle a s f L : Set (Site 3)) ∪ {u | ∃ i ∈ S, u ∈ (core i).cells})) := by
  intro core
  let A := openCornerBox a s lo hi
  let outer := fun i => localExitBox a s f L hi i (q i) T g
  let outside := A.cells \ (mode.nativeObstacle a s f L : Set (Site 3))
  have hSize (j : Fin 3) : (f j : ℤ) ≤ openCornerReach f L j := by
    have hl (k : Fin 3) : (f k : ℤ) ≤ L k := Int.ofNat_le.mpr (hL k)
    fin_cases j
    · simpa [openCornerReach] using hl 0
    · simp [openCornerReach]
    · simpa [openCornerReach] using hl 2
  have hNative : RegionPathConnected WireGridAdjacent outside := by
    apply (mode.nativeObstacle_downSet a s f L hL).complement_connected_with_entry_margins a s lo hi hLo
    · intro j
      have hw := hHi j
      have hz : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
      omega
    · intro u hu j
      have h := nativeObstacle_coordinate_bounds mode a s f L hL hu j
      have hh := hHi j
      exact ⟨h.1, by omega⟩
  have hOuter (i : Fin 3) (hiS : i ∈ S) {u : Site 3} (hu : u ∈ (outer i).cells) :
      u ∈ outside := by
    have h := (mem_cells_oriented _ _ _ _ _).mp hu
    refine ⟨(mem_cells_oriented a s lo hi u).mpr (fun j => ?_), fun hn => ?_⟩
    · have hw := h j
      have hl := hLo j
      by_cases he : j = i
      · subst j
        have hw' : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i ∧
            openCornerCoordinate a s u i < hi i := by simpa [outer, localExitBox] using hw
        have hn : (0 : ℤ) ≤ openCornerReach f L i := Int.natCast_nonneg _
        exact ⟨by omega, hw'.2⟩
      · have hw' : (q i j : ℤ) - g ≤ openCornerCoordinate a s u j ∧
            openCornerCoordinate a s u j < (q i j : ℤ) + 3 * (T : ℤ) + g := by
          simpa [outer, localExitBox, he] using hw
        have hb := hQ i hiS j he
        have hh := hHi j
        have hs := hSize j
        exact ⟨by omega, by omega⟩
    · have hn' := nativeObstacle_coordinate_bounds mode a s f L hL hn i
      have hh : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i := by
        simpa [outer, localExitBox] using (h i).1
      omega
  have hEnd (i : Fin 3) (hiS : i ∈ S) :
      Disjoint outside (StraightCorridorShell.endSites (outer i) (core i) i) := by
    apply Set.disjoint_left.mpr
    intro u hu he
    have hA := (mem_cells_oriented a s lo hi u).mp hu.1
    have hend : openCornerCoordinate a s u i = (openCornerReach f L i : ℤ) - 1 ∨
        openCornerCoordinate a s u i = hi i := by
      have hm := he.1
      cases hs : s i <;> simp [outer, localExitBox, openCornerBox, openCornerCoordinate, hs] at hm ⊢ <;>
        omega
    rcases hend with hNear | hFar
    · apply hu.2 (OpenCornerExteriorMode.exit_source_face_mem mode a s f L hL hf i (hAxis i hiS) hNear ?_)
      intro j hj
      have hh := he.2 j hj
      have hh' := hQ i hiS j hj
      have hcoord : (q i j : ℤ) ≤ openCornerCoordinate a s u j ∧
          openCornerCoordinate a s u j < (q i j : ℤ) + 3 * (T : ℤ) := by
        cases hs : s j <;>
          simp [core, localExitBox, openCornerBox, openCornerCoordinate, hs, hj] at hh ⊢ <;> omega
      omega
    · exact (not_lt_of_ge hFar.ge) (hA i).2
  have hSep (i : Fin 3) (_hiS : i ∈ S) (j : Fin 3) (hjS : j ∈ S) (hne : i ≠ j) :
      Disjoint ((outer i).cells \ (core i).cells) (core j).cells := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    have ha : (openCornerReach f L i : ℤ) ≤ openCornerCoordinate a s u i := by
      have hw := (mem_cells_oriented _ _ _ _ _).mp hu.1 i
      simpa [outer, localExitBox] using hw.1
    have hb : openCornerCoordinate a s u i < (q j i : ℤ) + 3 * (T : ℤ) := by
      have hw := (mem_cells_oriented _ _ _ _ _).mp hv i
      simpa [core, localExitBox, hne] using hw.2
    have hc := hQ j hjS i hne
    have hd := hSize i
    omega
  have h := StraightCorridorShell.ambient_sdiff_finite_cores_connected S outer core id (fun _ => g)
    (fun i _ => localExitBox_shell a s f L hi i (q i) T g (hHi i) hT) (fun _ _ => hg) hNative
    (fun i hiS _ hu => hOuter i hiS hu.1) hEnd hSep
  have he : outside \ {u | ∃ i ∈ S, u ∈ (core i).cells} =
      A.cells \ ((mode.nativeObstacle a s f L : Set (Site 3)) ∪ {u | ∃ i ∈ S, u ∈ (core i).cells}) := by
    ext u
    simp only [outside, Set.mem_diff, Set.mem_union]
    tauto
  rwa [he] at h







































end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.localOpenCornerExitExterior_connected_p2mProof_2886b47483f1 := @ContinuousRectangleTilings.localOpenCornerExitExterior_connected_p2mProof_2886b47483f1
