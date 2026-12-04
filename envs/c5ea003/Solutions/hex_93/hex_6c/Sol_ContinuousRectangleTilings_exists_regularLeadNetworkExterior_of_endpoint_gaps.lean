-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_regularLeadNetworkExterior_of_endpoint_gaps
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:54:41.330725+00:00
-- url     : https://prove2.me/submissions/6b357a18-887e-43d3-8ac4-d88d4871778a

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_11.hex_4c.Thm_ContinuousRectangleTilings_exists_attachRegularRoomShells
import Theorems.hex_83.hex_3c.Thm_ContinuousRectangleTilings_exists_regularRoomCorner_neighbor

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

/-! A connected coarse exterior for tubes meeting literal native room faces. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings



theorem TubeEndAttachment.endSites_disjoint {ι : Type} {S : Finset ι} {B : HalfOpenLatticeBox 3}
    {node : ι → HalfOpenLatticeBox 3} {outer core : HalfOpenLatticeBox 3} {axis : Fin 3}
    (A : TubeEndAttachment S B node outer core axis) :
    Disjoint (B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells})
      (StraightCorridorShell.endSites outer core axis) := by
  apply Set.disjoint_left.mpr
  intro u hu he
  obtain ⟨he | he, ht⟩ := he
  · rcases A.lower with hb | ⟨i, hi, hFace, hPos, hTrans⟩
    · have hh := (hu.1 axis).1
      omega
    · apply hu.2 ⟨i, hi, ?_⟩
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · exact ⟨(hTrans j hj).1.trans (ht j hj).1,
          (ht j hj).2.trans_le (hTrans j hj).2⟩
  · rcases A.upper with hb | ⟨i, hi, hFace, hPos, hTrans⟩
    · have hh := (hu.1 axis).2
      omega
    · apply hu.2 ⟨i, hi, ?_⟩
      intro j
      by_cases hj : j = axis
      · subst j
        omega
      · exact ⟨(hTrans j hj).1.trans (ht j hj).1,
          (ht j hj).2.trans_le (hTrans j hj).2⟩

/-- Remove actual separated native rooms and then their straight tube
cores. The shared native endpoint faces are allowed to touch the tubes.
Their end-neighbor exclusion follows from `TubeEndAttachment`. -/
theorem attachedTubeNetwork_exterior_connected {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (hNodeNest : ∀ i ∈ S, (node i).IsNestedIn B)
    (hNodePos : ∀ i ∈ S, ∀ j, (node i).lower j < (node i).upper j)
    (hNonspan : ∀ i ∈ S, ProjectedRodExterior.NonspanningTwo B (node i))
    (hNodePair : (S : Set ι).Pairwise fun i k => (node i).SeparatedBy (node k) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOuterNest : ∀ e ∈ T, (outer e).IsNestedIn B)
    (hOuterNode : ∀ e ∈ T, ∀ i ∈ S, Disjoint (outer e).cells (node i).cells)
    (hEnds : ∀ e ∈ T, TubeEndAttachment S B node (outer e) (core e) (axis e))
    (hTubePair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells) :
    RegionPathConnected WireGridAdjacent
      (B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells})) := by
  have hBase := ProjectedRodExterior.connected_exterior S B node hNodeNest hNodePos hNonspan hNodePair
  have hBaseEq : (cohortCommonExterior B S node : Set (Site 3)) =
      B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells} := by
    ext u
    simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_setOf_eq]
  rw [hBaseEq] at hBase
  have hLateral (e : ε) (he : e ∈ T) : (outer e).cells \ (core e).cells ⊆
      B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells} := by
    intro u hu
    refine ⟨fun j => ⟨(hOuterNest e he j).1.trans (hu.1 j).1,
      (hu.1 j).2.trans_le (hOuterNest e he j).2.2⟩, ?_⟩
    rintro ⟨i, hi, hui⟩
    exact Set.disjoint_left.mp (hOuterNode e he i hi) hu.1 hui
  have hResult := StraightCorridorShell.ambient_sdiff_finite_cores_connected T outer core axis g
    hShell hg hBase hLateral (fun e he => (hEnds e he).endSites_disjoint)
    (fun e he f hf hne => Set.disjoint_left.mpr fun _ hu hf' =>
      Set.disjoint_left.mp (hTubePair e he f hf hne) hu.1 hf')
  have hEq : (B.cells \ {u | ∃ i ∈ S, u ∈ (node i).cells}) \ {u | ∃ e ∈ T, u ∈ (core e).cells} =
      B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells}) := by
    ext u
    simp only [Set.mem_diff, Set.mem_union]
    tauto
  rwa [hEq] at hResult

/-- The actual endpoint grid gives a finite fat chart of the common
exterior. Node/tube contacts need no artificial positive gap. -/
theorem exists_attachedTubeNetwork_fatChart {ι ε : Type}
    (S : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ)
    (hNodeNest : ∀ i ∈ S, (node i).IsNestedIn B)
    (hNodePos : ∀ i ∈ S, ∀ j, (node i).lower j < (node i).upper j)
    (hNonspan : ∀ i ∈ S, ProjectedRodExterior.NonspanningTwo B (node i))
    (hNodePair : (S : Set ι).Pairwise fun i k => (node i).SeparatedBy (node k) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOuterNest : ∀ e ∈ T, (outer e).IsNestedIn B)
    (hOuterNode : ∀ e ∈ T, ∀ i ∈ S, Disjoint (outer e).cells (node i).cells)
    (hEnds : ∀ e ∈ T, TubeEndAttachment S B node (outer e) (core e) (axis e))
    (hTubePair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells)
    (levels : Fin 3 → Finset ℤ) (N fat : ℕ)
    (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodeCuts : ∀ i ∈ S, ∀ j, (node i).lower j ∈ levels j ∧ (node i).upper j ∈ levels j)
    (hCoreCuts : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)
    (hNE : (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)).Nonempty) :
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)),
      A.count ≤ (N * N) ^ 3 ∧ ∀ v, (A.cell v).IsGridCell levels := by
  classical
  let obstacle : ι ⊕ ε → HalfOpenLatticeBox 3 := Sum.elim node core
  let U := S.disjSum T
  have hExact : cohortCommonExterior B U obstacle =
      B.finsetCells \ (S.biUnion (fun i => (node i).finsetCells) ∪
        T.biUnion fun e => (core e).finsetCells) := by
    ext u
    simp [cohortCommonExterior, U, obstacle]
  have hSet : (cohortCommonExterior B U obstacle : Set (Site 3)) =
      B.cells \ ({u | ∃ i ∈ S, u ∈ (node i).cells} ∪ {u | ∃ e ∈ T, u ∈ (core e).cells}) := by
    rw [hExact]
    ext u
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  have hConn := attachedTubeNetwork_exterior_connected S T B node outer core axis g
    hNodeNest hNodePos hNonspan hNodePair hShell hg hOuterNest hOuterNode hEnds hTubePair
  rw [← hSet] at hConn
  obtain ⟨n, cell, root, hn, hCover, hDisjoint, hWidth, hGrid, hConnected⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid levels B U obstacle N fat hN hAmbient
      (by intro i hi; cases i with
          | inl i => exact hNodeCuts i (Finset.inl_mem_disjSum.mp hi)
          | inr e => exact hCoreCuts e (Finset.inr_mem_disjSum.mp hi))
      hGap hConn (hExact ▸ hNE)
  exact ⟨⟨n, cell, root, hCover.trans hExact, hDisjoint, hWidth, hConnected⟩, hn, hGrid⟩

end ContinuousRectangleTilings

end

/-!
# Positive exteriors from actual common-phase endpoint geometry

The cut list is constructed from the literal boxes. Its cardinality is
bounded by the obstacle count; its fat spacing follows from the actual
common endpoint phase. No spacing assertion is inferred from disjointness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedRodExterior



theorem endpointLevels_card {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3)
    (R : ι → HalfOpenLatticeBox 3) (j : Fin 3) : (endpointLevels I B R j).card ≤ 2 * I.card + 2 := by
  classical
  have h0 := Finset.card_insert_le (B.lower j)
    (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))
  have h1 := Finset.card_insert_le (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j))
  have h2 := Finset.card_union_le (I.image (fun i => (R i).lower j)) (I.image (fun i => (R i).upper j))
  have h3 : (I.image (fun i => (R i).lower j)).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (fun i => (R i).upper j)).card ≤ I.card := Finset.card_image_le
  change (insert (B.lower j) (insert (B.upper j) ((I.image (fun i => (R i).lower j)) ∪ I.image (fun i => (R i).upper j)))).card ≤ _
  omega





end ContinuousRectangleTilings.ProjectedRodExterior

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

end

/-! Locate literal preselected receiver windows in the exact endpoint chart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.retains_gridCell {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels) (window : HalfOpenLatticeBox 3)
    (hWindow : window.IsGridCell levels) (hLower : window.lower ∈ region) :
    ∃ v, A.cell v = window := by
  classical
  rw [← A.cover] at hLower
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hLower
  refine ⟨v, (hGrid v).eq_of_common_site hWindow
    (((A.cell v).mem_finsetCells_iff _).mp hv) ?_⟩
  exact fun j => ⟨le_rfl, (hWindow j).2.2.1⟩



end ContinuousRectangleTilings

end

/-! Positive projected exteriors for any separated finite set of literal cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- Build the common late chart from actual physical node and tube
geometry. The full raw native boxes stay removed. Each regular room is
restored outside its inner core and actual occupied face arms. -/
theorem exists_regularLeadNetworkExterior_of_endpoint_gaps_p2mProof_7523bf656d8d {κ V ε : Type} [Fintype κ] [Fintype V]
    (T : Finset ε) (B : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (room inner : V → HalfOpenLatticeBox 3) (arms : V → Finset AnnularRoomIndex)
    (outer core : ε → HalfOpenLatticeBox 3) (axis : ε → Fin 3) (g : ε → ℤ)
    (fat : ℕ) (hp : 0 < fat) :
    let node : κ ⊕ V → HalfOpenLatticeBox 3 := Sum.elim raw room
    let I := (Finset.univ : Finset (κ ⊕ V))
    let all := (I.disjSum T).disjSum (Finset.univ : Finset V)
    let atlasBox : ((κ ⊕ V) ⊕ ε) ⊕ V → HalfOpenLatticeBox 3 := Sum.elim (Sum.elim node core) inner
    let levels := endpointLevels all B atlasBox
    let N := 2 * all.card + 2
    EndpointGaps all B atlasBox fat →
    (∀ i, (node i).IsNestedIn B) → (∀ i j, (node i).lower j < (node i).upper j) →
    (∀ i, NonspanningTwo B (node i)) →
    (Pairwise fun i k => (node i).SeparatedBy (node k) 1) →
    (∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e)) →
    (∀ e ∈ T, 0 < g e) →
    (∀ e ∈ T, (outer e).IsNestedIn B) →
    (∀ e ∈ T, ∀ i, Disjoint (outer e).cells (node i).cells) →
    (∀ e ∈ T, TubeEndAttachment I B node (outer e) (core e) (axis e)) →
    (∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (outer e).cells (core f).cells) →
    (∀ v, AnnularRoomMargins (room v) (inner v) (fat : ℤ)) →
    (∀ v, arms v ⊆ annularRoomArms) →
    (∀ v e, e ∈ T → ∀ x ∈ (room v).cells,
      x ∈ StraightCorridorShell.endSites (outer e) (core e) (axis e) →
      ∀ j ≠ axis e, (inner v).lower j ≤ x j ∧ x j < (inner v).upper j) →
    let background := B.finsetCells \ (I.biUnion (fun i => (node i).finsetCells) ∪
      T.biUnion fun e => (core e).finsetCells)
    let reserved := (Finset.univ.biUnion fun i => (raw i).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells
    let occupied (v : V) := (inner v).finsetCells ∪
      (arms v).biUnion fun a => (annularGridCell (room v) (inner v) a).finsetCells
    background.Nonempty →
    ∃ A : ExteriorFatChart fat (B.finsetCells \ (reserved ∪ Finset.univ.biUnion occupied)),
      A.count ≤ (N * N) ^ 3 + 26 * Fintype.card V ∧
      (∀ x : HalfOpenLatticeBox 3, x.IsGridCell levels → x.lower ∈ background → ∃ v, A.cell v = x) ∧
      ∀ v (c : AnnularRetainedRoom (room v) (inner v) (arms v)), ∃ w, A.cell w = c.cell := by
  classical
  intro node I all atlasBox levels N hGaps hNodes hPos hNonspan hPair hShell hg hOuter hOutNode
    hEnds hTube hRoom hArms hCenter background reserved occupied hNE
  have hFat := Int.natCast_pos.mpr hp
  have hCount : ∀ j, (levels j).card ≤ N := endpointLevels_card all B atlasBox
  have hAmbient (j : Fin 3) : B.lower j ∈ levels j ∧ B.upper j ∈ levels j := by
    simp [levels, endpointLevels]
  have hCuts (q : ((κ ⊕ V) ⊕ ε) ⊕ V) (hq : q ∈ all) (j : Fin 3) :
      (atlasBox q).lower j ∈ levels j ∧ (atlasBox q).upper j ∈ levels j := by
    simp only [levels, endpointLevels, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))⟩
  have hn (i : κ ⊕ V) (j : Fin 3) : (node i).lower j ∈ levels j ∧ (node i).upper j ∈ levels j :=
    hCuts (.inl (.inl i)) (Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))) j
  have ht (e : ε) (he : e ∈ T) (j : Fin 3) : (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j :=
    hCuts (.inl (.inr e)) (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr he)) j
  have hi (v : V) (j : Fin 3) : (inner v).lower j ∈ levels j ∧ (inner v).upper j ∈ levels j :=
    hCuts (.inr v) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)) j
  obtain ⟨A₀, hA₀, hGrid⟩ := exists_attachedTubeNetwork_fatChart I T B node outer core axis g
    (fun i _ => hNodes i) (fun i _ => hPos i) (fun i _ => hNonspan i)
    (fun _ _ _ _ h => hPair h) hShell hg hOuter (fun e he i _ => hOutNode e he i) hEnds hTube
    levels N fat hCount hAmbient (fun i _ => hn i) ht hGaps hNE
  have hInside (v : V) : (room v).finsetCells ⊆ B.finsetCells \ reserved := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hNodes (.inr v)).finsetCells_subset hx, ?_⟩
    intro hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨i, _, hi'⟩ := Finset.mem_biUnion.mp hc
      exact Finset.disjoint_left.mp ((hPair (Sum.inr_ne_inl : (Sum.inr v : κ ⊕ V) ≠ Sum.inl i)).disjoint_finsetCells
        (by norm_num)) hx hi'
    · obtain ⟨e, he, ht'⟩ := Finset.mem_biUnion.mp hc
      have hIn := ((hShell e he).nested (hg e he).le).finsetCells_subset ht'
      exact Set.disjoint_left.mp (hOutNode e he (.inr v)) (((outer e).mem_finsetCells_iff x).mp hIn)
        (((room v).mem_finsetCells_iff x).mp hx)
  have hRooms : Pairwise fun v w => Disjoint (room v).finsetCells (room w).finsetCells :=
    fun v w hne => (hPair (fun h => hne (Sum.inr.inj h))).disjoint_finsetCells (by norm_num)
  let bulk := B.finsetCells \ (reserved ∪ Finset.univ.biUnion fun v => (room v).finsetCells)
  have hEq : bulk = background := by
    ext x
    simp only [bulk, background, reserved, I, node, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hB, hNo⟩
      refine ⟨hB, ?_⟩
      rintro (⟨(i | v), hx⟩ | ⟨e, he, hx⟩)
      · exact hNo (Or.inl (Or.inl ⟨i, hx⟩))
      · exact hNo (Or.inr ⟨v, hx⟩)
      · exact hNo (Or.inl (Or.inr ⟨e, he, hx⟩))
    · rintro ⟨hB, hNo⟩
      refine ⟨hB, ?_⟩
      rintro ((⟨i, hx⟩ | ⟨e, he, hx⟩) | ⟨v, hx⟩)
      · exact hNo (Or.inl ⟨.inl i, hx⟩)
      · exact hNo (Or.inr ⟨e, he, hx⟩)
      · exact hNo (Or.inl ⟨.inr v, hx⟩)
  have transport : ∀ {U W : Finset (Site 3)}, U = W →
      ∀ A : ExteriorFatChart fat U, (∀ v, (A.cell v).IsGridCell levels) →
      ∃ C : ExteriorFatChart fat W, C.count = A.count ∧
        (∀ v, (C.cell v).IsGridCell levels) ∧
        ∀ v, ∃ u, C.cell u = A.cell v := by
    intro U W he C hC
    subst W
    exact ⟨C, rfl, hC, fun v => ⟨v, rfl⟩⟩
  obtain ⟨A, hCA, hCG, hKeep⟩ := transport hEq.symm A₀ hGrid
  have hTouch (v : V) : ∃ c : AnnularRetainedRoom (room v) (inner v) (arms v),
      ∃ x ∈ c.cell.cells, ∃ y ∈ bulk, WireGridAdjacent y x := by
    rw [hEq]
    exact exists_regularRoomCorner_neighbor I T B node outer core axis g (.inr v) (Finset.mem_univ _) (inner v)
      fat hFat (hRoom v) (arms v) (hArms v) (hNodes (.inr v)) (hNonspan (.inr v))
      (fun _ _ _ _ h => hPair h) hShell hg (fun e he => hOutNode e he (.inr v)) (hCenter v)
  obtain ⟨A', hA', hCarry, hShells⟩ :=
    exists_attachRegularRoomShells B.finsetCells reserved room inner arms fat hFat hRoom hArms
      hInside hRooms levels (fun v j => ⟨hn (.inr v) j, hi v j⟩) hGaps A hCG hTouch
  refine ⟨A', hA'.trans (Nat.add_le_add_right (hCA ▸ hA₀) _), ?_, hShells⟩
  intro x hx hx'
  obtain ⟨v, hv⟩ := A₀.retains_gridCell levels hGrid x hx hx'
  obtain ⟨u, hu⟩ := hKeep v
  obtain ⟨w, hw⟩ := hCarry u
  exact ⟨w, hw.trans (hu.trans hv)⟩





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_regularLeadNetworkExterior_of_endpoint_gaps_p2mProof_7523bf656d8d := @ContinuousRectangleTilings.exists_regularLeadNetworkExterior_of_endpoint_gaps_p2mProof_7523bf656d8d
