-- Prove2me | Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
-- name    : RectangleTilingsBoundedHoleSchedule
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:42:45.647026+00:00
-- url     : https://prove2.me/theorems/6a1690b3-3ec0-5267-9269-b48e80b6e340
-- title:
--   RectangleTilingsBoundedHoleSchedule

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
import Definitions.hex_81.hex_36.Def_RectangleTilingsVerticalStageTranslation
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-!
# Exact physical classification of bounded three-dimensional holes

The classification uses the original integer endpoints.  No hole is enlarged,
moved, or replaced by a congruent port.  The interior class means interior in
the first (time) coordinate; it need not meet a transverse face.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
namespace BoundedHoleSchedule

variable {ι : Type}

def depth (Q : HalfOpenLatticeBox 3) : ℕ := (Q.upper 0 - Q.lower 0).toNat

def footprint (Q : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 2 := tailLatticeBox Q

def bottomPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).lower 0 = start)

def topPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (finish : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).upper 0 = finish)

def interiorPorts (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start finish : ℤ) : Finset ι :=
  ports.filter (fun p => (Q p).lower 0 ≠ start ∧ (Q p).upper 0 ≠ finish)

@[simp] theorem mem_bottomPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {p : ι} :
    p ∈ bottomPorts ports Q start ↔ p ∈ ports ∧ (Q p).lower 0 = start := by
  simp [bottomPorts]

@[simp] theorem mem_topPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {finish : ℤ} {p : ι} :
    p ∈ topPorts ports Q finish ↔ p ∈ ports ∧ (Q p).upper 0 = finish := by
  simp [topPorts]

@[simp] theorem mem_interiorPorts {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    {start finish : ℤ} {p : ι} :
    p ∈ interiorPorts ports Q start finish ↔
      p ∈ ports ∧ (Q p).lower 0 ≠ start ∧ (Q p).upper 0 ≠ finish := by
  simp [interiorPorts]

theorem depth_cast (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    (depth Q : ℤ) = Q.upper 0 - Q.lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr hQ)

theorem prism_eq (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    tailPrismBox (Q.lower 0) (depth Q) (footprint Q) = Q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, footprint, tailLatticeBox, depth_cast Q hQ]

theorem prismCells_eq (Q : HalfOpenLatticeBox 3) (hQ : Q.lower 0 ≤ Q.upper 0) :
    tailPrismCells (Q.lower 0) (depth Q) (footprint Q).finsetCells = Q.finsetCells := by
  rw [tailPrismCells_box, prism_eq Q hQ]

theorem port_partition [DecidableEq ι] (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start finish : ℤ) :
    bottomPorts ports Q start ∪ interiorPorts ports Q start finish ∪ topPorts ports Q finish = ports := by
  classical
  ext p
  simp only [Finset.mem_union, mem_bottomPorts, mem_interiorPorts, mem_topPorts]
  tauto









theorem physical_union_eq {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}
    (start : ℤ) (height : ℕ) (hNested : ∀ p ∈ ports,
      start ≤ (Q p).lower 0 ∧ (Q p).lower 0 ≤ (Q p).upper 0 ∧
        (Q p).upper 0 ≤ start + (height : ℤ)) :
    bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
        (fun p => depth (Q p)) start ∪
      absoluteSidePortHoles (interiorPorts ports Q start (start + height))
        (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∪
      terminalTopHoles start height (topPorts ports Q (start + height))
        (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p)) =
      ports.biUnion (fun p => (Q p).finsetCells) := by
  classical
  have hBottom (p : ι) (hp : p ∈ bottomPorts ports Q start) :
      tailPrismCells start (depth (Q p)) (footprint (Q p)).finsetCells = (Q p).finsetCells := by
    obtain ⟨hm, he⟩ := mem_bottomPorts.mp hp
    rw [← he]
    exact prismCells_eq _ (hNested p hm).2.1
  have hTop (p : ι) (hp : p ∈ topPorts ports Q (start + height)) :
      terminalTopHole start height (depth (Q p)) (footprint (Q p)).finsetCells =
        (Q p).finsetCells := by
    obtain ⟨hm, he⟩ := mem_topPorts.mp hp
    have hn := hNested p hm
    have hd := depth_cast (Q p) hn.2.1
    have hdh : depth (Q p) ≤ height := by omega
    have hs : start + ((height - depth (Q p) : ℕ) : ℤ) = (Q p).lower 0 := by omega
    rw [terminalTopHole, hs]
    exact prismCells_eq _ hn.2.1
  conv_rhs => rw [← port_partition ports Q start (start + height)]
  ext u
  simp only [bottomPortHoles, absoluteSidePortHoles, terminalTopHoles,
    Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ((⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) | ⟨p, hp, hu⟩)
    · exact ⟨p, Or.inl (Or.inl hp), (hBottom p hp) ▸ hu⟩
    · exact ⟨p, Or.inl (Or.inr hp),
        (prismCells_eq _ (hNested p (mem_interiorPorts.mp hp).1).2.1) ▸ hu⟩
    · exact ⟨p, Or.inr hp, (hTop p hp) ▸ hu⟩
  · rintro ⟨p, ((hp | hp) | hp), hu⟩
    · exact Or.inl (Or.inl ⟨p, hp, (hBottom p hp).symm ▸ hu⟩)
    · exact Or.inl (Or.inr ⟨p, hp,
        (prismCells_eq _ (hNested p (mem_interiorPorts.mp hp).1).2.1).symm ▸ hu⟩)
    · exact Or.inr ⟨p, hp, (hTop p hp).symm ▸ hu⟩

/-- Original geometric hypotheses, including contact with any ambient
face.  Every bound applies to the literal boxes, before classification. -/
structure Geometry (C bound margin : ℕ) (gap : ℤ) (start : ℤ) (height : ℕ)
    (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) : Prop where
  nested : ∀ p ∈ ports, (Q p).IsNestedIn (tailPrismBox start height base)
  thick : ∀ p ∈ ports, ∀ j, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j
  bounded : ∀ p ∈ ports, ∀ j, (Q p).upper j - (Q p).lower j ≤ (bound : ℤ)
  lowerGap : ∀ p ∈ ports, ∀ j,
    (Q p).lower j = (tailPrismBox start height base).lower j ∨
      (margin : ℤ) ≤ (Q p).lower j - (tailPrismBox start height base).lower j
  upperGap : ∀ p ∈ ports, ∀ j,
    (Q p).upper j = (tailPrismBox start height base).upper j ∨
      (margin : ℤ) ≤ (tailPrismBox start height base).upper j - (Q p).upper j
  separated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (Q p).SeparatedBy (Q q) gap

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

theorem normal_nested (h : Geometry C bound margin gap start height base ports Q) (p : ι) (hp : p ∈ ports) :
    start ≤ (Q p).lower 0 ∧ (Q p).lower 0 ≤ (Q p).upper 0 ∧
      (Q p).upper 0 ≤ start + (height : ℤ) := by
  simpa only [tailPrismBox, Fin.cons_zero] using h.nested p hp 0

theorem depth_le (h : Geometry C bound margin gap start height base ports Q) (p : ι) (hp : p ∈ ports) :
    depth (Q p) ≤ bound := by
  have hd := depth_cast (Q p) (h.normal_nested p hp).2.1
  have hb := h.bounded p hp 0
  omega





theorem footprint_nested (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) : (footprint (Q p)).IsNestedIn base := by
  intro j
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.nested p hp j.succ

theorem footprint_thick (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (C : ℤ) ≤ (footprint (Q p)).upper j - (footprint (Q p)).lower j :=
  h.thick p hp j.succ



theorem footprint_lowerGap (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (footprint (Q p)).lower j = base.lower j ∨
      (margin : ℤ) ≤ (footprint (Q p)).lower j - base.lower j := by
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.lowerGap p hp j.succ

theorem footprint_upperGap (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ ports) (j : Fin 2) :
    (footprint (Q p)).upper j = base.upper j ∨
      (margin : ℤ) ≤ base.upper j - (footprint (Q p)).upper j := by
  simpa only [footprint, tailLatticeBox, tailPrismBox, Fin.cons_succ] using h.upperGap p hp j.succ

/-- Interior temporal events retain the full original endpoint margins. -/
theorem interior_margins (h : Geometry C bound margin gap start height base ports Q)
    (p : ι) (hp : p ∈ interiorPorts ports Q start (start + height)) :
    start + (margin : ℤ) ≤ (Q p).lower 0 ∧
      (Q p).lower 0 + (depth (Q p) : ℤ) + (margin : ℤ) ≤ start + (height : ℤ) := by
  obtain ⟨hm, hl, hu⟩ := mem_interiorPorts.mp hp
  have hlo := (h.lowerGap p hm 0).resolve_left (by simpa only [tailPrismBox, Fin.cons_zero] using hl)
  have hhi := (h.upperGap p hm 0).resolve_left (by simpa only [tailPrismBox, Fin.cons_zero] using hu)
  simp only [tailPrismBox, Fin.cons_zero] at hlo hhi
  have hd := depth_cast (Q p) (h.normal_nested p hm).2.1
  omega







theorem physical_union (h : Geometry C bound margin gap start height base ports Q) :
    bottomPortHoles (bottomPorts ports Q start) (fun p => footprint (Q p))
        (fun p => depth (Q p)) start ∪
      absoluteSidePortHoles (interiorPorts ports Q start (start + height))
        (fun p => footprint (Q p)) (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∪
      terminalTopHoles start height (topPorts ports Q (start + height))
        (fun p => (footprint (Q p)).finsetCells) (fun p => depth (Q p)) =
      ports.biUnion (fun p => (Q p).finsetCells) :=
  physical_union_eq start height h.normal_nested







theorem cells_pairwiseDisjoint (h : Geometry C bound margin gap start height base ports Q)
    (hgap : 0 ≤ gap) : (ports : Set ι).PairwiseDisjoint (fun p => (Q p).finsetCells) := by
  intro p hp q hq hpq
  exact (h.separated p hp q hq hpq).disjoint_finsetCells hgap

end Geometry



namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}





end Geometry

/-- Convert an arbitrary ambient integer box to its exact normal prism
representation. This does not require an ambient anchor at the origin. -/
theorem geometry_of_ambient (ambient : HalfOpenLatticeBox 3)
    (hordered : ambient.lower 0 ≤ ambient.upper 0) (C bound margin : ℕ) (gap : ℤ)
    (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (hnested : ∀ p ∈ ports, (Q p).IsNestedIn ambient)
    (hthick : ∀ p ∈ ports, ∀ j, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j)
    (hbounded : ∀ p ∈ ports, ∀ j, (Q p).upper j - (Q p).lower j ≤ (bound : ℤ))
    (hlower : ∀ p ∈ ports, ∀ j, (Q p).lower j = ambient.lower j ∨
      (margin : ℤ) ≤ (Q p).lower j - ambient.lower j)
    (hupper : ∀ p ∈ ports, ∀ j, (Q p).upper j = ambient.upper j ∨
      (margin : ℤ) ≤ ambient.upper j - (Q p).upper j)
    (hseparated : ∀ p ∈ ports, ∀ q ∈ ports, p ≠ q → (Q p).SeparatedBy (Q q) gap) :
    Geometry C bound margin gap (ambient.lower 0) (depth ambient) (footprint ambient) ports Q := by
  have hp := prism_eq ambient hordered
  exact ⟨by simpa only [hp] using hnested, hthick, hbounded,
    by simpa only [hp] using hlower, by simpa only [hp] using hupper, hseparated⟩

/-- Work-band size is monotone in the number of original holes. -/
theorem sidePortWorkBound_mono (M : ℕ+) (initial padding : ℕ) (work : ℕ → ℕ)
    (hwork : Monotone work) : Monotone (sidePortWorkBound M initial padding work) := by
  intro n m hnm
  have hh := eventClusterHullBound_mono initial padding M (fun D => work D + M) hnm
  unfold sidePortWorkBound eventClusterWorkBound
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add hh (Nat.add_le_add_right (hwork hh) _)) _) _

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

/-- The original endpoint clearance supplies prescribed bottom and top
work buffers. The schedule bounds depend on the original finite count,
even though only the normal-interior holes are scheduled. -/
theorem exists_buffered_interiorSchedule [DecidableEq ι]
    (h : Geometry C bound margin gap start height base ports Q)
    (M : ℕ+) (padding : ℕ) (work : ℕ → ℕ) (hwork : Monotone work)
    (before after : ℕ) (hheight : before + after ≤ height)
    (hbefore : before + sidePortWorkBound M bound padding work ports.card ≤ margin)
    (hafter : after + sidePortWorkBound M bound padding work ports.card ≤ margin) :
    let events := interiorPorts ports Q start (start + height)
    let hull := fun S => eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S
    let env := fun S => sidePortWorkInterval M padding work (hull S)
    ∃ (clusters : Finset (Finset ι)) (ordered : List (Finset ι)),
      IsEventPartition events clusters ∧ clusters.card ≤ ports.card ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun A B => (env A).upper < (env B).lower) ∧
      clusters.biUnion (fun S => absoluteSidePortHoles S (fun p => footprint (Q p))
        (fun p => (Q p).lower 0) (fun p => depth (Q p))) =
          absoluteSidePortHoles events (fun p => footprint (Q p))
            (fun p => (Q p).lower 0) (fun p => depth (Q p)) ∧
      (∀ S ∈ clusters, (env S).width ≤ sidePortWorkBound M bound padding work ports.card ∧
        start + (before : ℤ) ≤ (env S).lower ∧
        (env S).upper + (after : ℤ) ≤ start + (height : ℤ) ∧
        (M : ℤ) ∣ (env S).lower ∧ (M : ℤ) ∣ (env S).upper ∧
        (hull S).width ≤ eventClusterHullBound bound padding M (fun D => work D + M) ports.card) := by
  classical
  let events := interiorPorts ports Q start (start + height)
  let hull := fun S => eventPhysicalHull (fun p => sidePortEvent ((Q p).lower 0) (depth (Q p))) S
  let env := fun S => sidePortWorkInterval M padding work (hull S)
  let ambient : EventInterval :=
    ⟨start + (before : ℤ), start + (height : ℤ) - (after : ℤ), by omega⟩
  have hCard : events.card ≤ ports.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBudget := sidePortWorkBound_mono M bound padding work hwork hCard
  have hMargin (p : ι) (hp : p ∈ events) :
      ambient.lower + (sidePortWorkBound M bound padding work events.card : ℤ) ≤ (Q p).lower 0 ∧
        (Q p).lower 0 + (depth (Q p) : ℤ) +
          (sidePortWorkBound M bound padding work events.card : ℤ) ≤ ambient.upper := by
    obtain ⟨hl, hu⟩ := h.interior_margins p hp
    change start + (before : ℤ) + _ ≤ _ ∧ _ ≤ start + (height : ℤ) - (after : ℤ)
    constructor <;> omega
  obtain ⟨clusters, hPart, hc, hHull, hEnv, hApart⟩ :=
    exists_sidePortWorkSchedule M bound padding work hwork events (fun p => (Q p).lower 0)
      (fun p => depth (Q p)) ambient
      (fun p hp => h.depth_le p (mem_interiorPorts.mp hp).1) hMargin
  obtain ⟨ordered, hNodup, hList, hOrder⟩ := EventInterval.exists_chronological_list clusters env hApart
  refine ⟨clusters, ordered, hPart, hc.trans hCard, hNodup, hList, hOrder,
    hPart.absoluteSidePortHoles (fun p => footprint (Q p)) (fun p => (Q p).lower 0)
      (fun p => depth (Q p)), ?_⟩
  intro S hS
  obtain ⟨hw, hl, hu⟩ := hEnv S hS
  have hd := eventWorkEnvelope_dvd (M : ℕ) padding (fun D => work D + M) M.pos (hull S)
  have hu' : (env S).upper + (after : ℤ) ≤ start + (height : ℤ) := by
    have hu'' : (env S).upper ≤ start + (height : ℤ) - (after : ℤ) := hu
    omega
  exact ⟨hw.trans hBudget, hl, hu', hd.1, hd.2,
    (hHull S hS).trans (eventClusterHullBound_mono bound padding M (fun D => work D + M) hCard)⟩

end Geometry

/-- Equal lower endpoints exclude separation in the normal direction. -/
theorem footprint_separated_of_same_lower {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (hsep : A.SeparatedBy B gap) (hgap : 0 ≤ gap)
    (hA : A.lower 0 < A.upper 0) (hB : B.lower 0 < B.upper 0)
    (he : A.lower 0 = B.lower 0) : (footprint A).SeparatedBy (footprint B) gap := by
  obtain ⟨j, hj⟩ := hsep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  rintro (h | h) <;> omega

/-- Equal upper endpoints exclude separation in the normal direction. -/
theorem footprint_separated_of_same_upper {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (hsep : A.SeparatedBy B gap) (hgap : 0 ≤ gap)
    (hA : A.lower 0 < A.upper 0) (hB : B.lower 0 < B.upper 0)
    (he : A.upper 0 = B.upper 0) : (footprint A).SeparatedBy (footprint B) gap := by
  obtain ⟨j, hj⟩ := hsep
  refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
  rintro (h | h) <;> omega



namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

theorem bottom_clearance (h : Geometry C bound margin gap start height base ports Q) (hC : 0 < C)
    (hmargin : C ≤ margin) (hgap : 6 * (C : ℤ) ≤ gap)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j) :
    BottomPortClearance C base (bottomPorts ports Q start) (fun p => footprint (Q p)) := by
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact h.footprint_nested p (mem_bottomPorts.mp hp).1
  · intro p hp
    exact h.footprint_thick p (mem_bottomPorts.mp hp).1
  · intro p hp
    intro j
    exact (h.footprint_lowerGap p (mem_bottomPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp
    intro j
    exact (h.footprint_upperGap p (mem_bottomPorts.mp hp).1 j).imp id (fun hj => by omega)
  · intro p hp q hq hpq
    obtain ⟨hpm, hpl⟩ := mem_bottomPorts.mp hp
    obtain ⟨hqm, hql⟩ := mem_bottomPorts.mp hq
    have hpos (r : ι) (hr : r ∈ ports) : (Q r).lower 0 < (Q r).upper 0 := by
      have ht := h.thick r hr 0
      omega
    obtain ⟨j, hj⟩ := footprint_separated_of_same_lower (h.separated p hpm q hqm hpq)
      (by omega) (hpos p hpm) (hpos q hqm) (hpl.trans hql.symm)
    exact ⟨j, hj.imp (fun hx => by omega) (fun hx => by omega)⟩







end Geometry

def normalShift (shift : ℤ) : Site 3 := Pi.single 0 shift

theorem tailPrismBox_translate_normal (start shift : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    (tailPrismBox start height base).translate (normalShift shift) =
      tailPrismBox (start + shift) height base := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [HalfOpenLatticeBox.translate, tailPrismBox, normalShift, Fin.succ_ne_zero] <;> omega

@[simp] theorem footprint_translate_normal (Q : HalfOpenLatticeBox 3) (shift : ℤ) :
    footprint (Q.translate (normalShift shift)) = footprint Q := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [footprint, tailLatticeBox, HalfOpenLatticeBox.translate, normalShift, Fin.succ_ne_zero]

@[simp] theorem depth_translate_normal (Q : HalfOpenLatticeBox 3) (shift : ℤ) :
    depth (Q.translate (normalShift shift)) = depth Q := by
  simp [depth, HalfOpenLatticeBox.translate, normalShift]

namespace Geometry

variable {C bound margin : ℕ} {gap start : ℤ} {height : ℕ} {base : HalfOpenLatticeBox 2}
    {ports : Finset ι} {Q : ι → HalfOpenLatticeBox 3}

/-- Literal translation in the normal coordinate preserves every
geometric hypothesis and leaves the transverse footprints unchanged. -/
theorem translate_normal (h : Geometry C bound margin gap start height base ports Q) (shift : ℤ) :
    Geometry C bound margin gap (start + shift) height base ports
      (fun p => (Q p).translate (normalShift shift)) := by
  have hAmbient := tailPrismBox_translate_normal start shift height base
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← hAmbient]
    intro j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_le_add_iff_left] using h.nested p hp j
  · intro p hp j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.thick p hp j
  · intro p hp j
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_sub_add_left_eq_sub] using h.bounded p hp j
  · intro p hp j
    rw [← hAmbient]
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj,
      add_sub_add_left_eq_sub] using h.lowerGap p hp j
  · intro p hp j
    rw [← hAmbient]
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj,
      add_sub_add_left_eq_sub] using h.upperGap p hp j
  · intro p hp q hq hpq
    obtain ⟨j, hj⟩ := h.separated p hp q hq hpq
    refine ⟨j, ?_⟩
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    rcases hj with hj | hj
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- One common normal translation puts the complete physical problem at
phase zero, for every possible period, without changing any size bound. -/
theorem normalize_start (h : Geometry C bound margin gap start height base ports Q) :
    Geometry C bound margin gap 0 height base ports (fun p => (Q p).translate (normalShift (-start))) := by
  simpa only [add_neg_cancel] using h.translate_normal (-start)

end Geometry



/-- The normalized forbidden region is precisely the translate of all
original physical cells, with the same index set. -/
theorem physical_cells_normalize (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) :
    ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells) =
      (ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u) := by
  classical
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro p _
  ext u
  constructor
  · intro hu
    refine Finset.mem_image.mpr ⟨u - normalShift (-start), ?_, by abel⟩
    apply ((Q p).mem_finsetCells_iff _).mpr
    apply ((Q p).mem_translate_iff (normalShift (-start)) (u - normalShift (-start))).mp
    have he : normalShift (-start) + (u - normalShift (-start)) = u := by abel
    rw [he]
    exact (((Q p).translate (normalShift (-start))).mem_finsetCells_iff u).mp hu
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    apply (((Q p).translate (normalShift (-start))).mem_finsetCells_iff _).mpr
    exact ((Q p).mem_translate_iff (normalShift (-start)) v).mpr (((Q p).mem_finsetCells_iff v).mp hv)

theorem punctured_region_normalize (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
    (start : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    tailPrismCells 0 height base.finsetCells \
        ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells) =
      (tailPrismCells start height base.finsetCells \
        ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u) := by
  classical
  have hinj : Function.Injective (fun u : Site 3 => normalShift (-start) + u) :=
    fun _ _ h => add_left_cancel h
  rw [physical_cells_normalize, Finset.image_sdiff _ _ hinj]
  have hPrism := tailPrismCells_rebase start (-start) height base.finsetCells
  simpa only [add_neg_cancel] using congrArg
    (fun U => U \ (ports.biUnion (fun p => (Q p).finsetCells)).image (fun u => normalShift (-start) + u)) hPrism

/-- Solving the phase-zero translated puncture problem solves exactly
the original physical problem, and conversely. -/
theorem tiling_normalize_iff (P : Finset (Box 3)) (ports : Finset ι)
    (Q : ι → HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ) (base : HalfOpenLatticeBox 2) :
    FiniteRegionTiling P (tailPrismCells 0 height base.finsetCells \
      ports.biUnion (fun p => ((Q p).translate (normalShift (-start))).finsetCells)) ↔
    FiniteRegionTiling P (tailPrismCells start height base.finsetCells \
      ports.biUnion (fun p => (Q p).finsetCells)) := by
  rw [punctured_region_normalize]
  constructor
  · intro h
    have ht := h.translate_image (-normalShift (-start))
    simpa only [Finset.image_image, Function.comp_def, neg_add_cancel_left, Finset.image_id'] using ht
  · intro h
    exact h.translate_image (normalShift (-start))

end BoundedHoleSchedule
end ContinuousRectangleTilings


