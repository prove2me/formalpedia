-- Prove2me | Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
-- name    : RectangleTilingsTerminalCapThree
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:26.691074+00:00
-- url     : https://prove2.me/theorems/024ca2b3-62b1-542a-81c0-b9b1d7e4289c
-- title:
--   RectangleTilingsTerminalCapThree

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_90.hex_72.Def_RectangleTilingsHoleEventThree
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion

/-!
# Literal terminal caps in dimension three

The incoming state reserves full-height columns off the top footprints
and shortened prefixes on the footprints. The actual top holes occupy
their literal heights. A residue patch accounts for the rest of the
terminal charge, while the periodic background is positively filled.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Choose the terminal height in the total height's residue class with
room for the deepest top port and the minimum input type. -/
theorem exists_terminalCapHeight (M minimum depth total : ℕ) (hM : 0 < M)
    (htotal : minimum + depth + M ≤ total) :
    ∃ height : ℕ, minimum + depth ≤ height ∧ height < minimum + depth + M ∧
      height ≤ total ∧ M ∣ total - height := by
  obtain ⟨z, hlo, hhi, hmod, _⟩ := exists_residueCorrect_avoiding_endpoints ∅ 0 M 0
    ((minimum + depth : ℕ) : ℤ) total (by simp) hM
  simp only [endpointAvoidanceWidth, zero_mul, add_zero] at hhi
  let height := z.toNat
  have hz : (height : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hheight : height ≤ total := by omega
  refine ⟨height, by omega, by omega, hheight, ?_⟩
  apply Int.natCast_dvd_natCast.mp
  rw [Int.ofNat_sub hheight, hz]
  exact hmod.dvd

def terminalTopHole (start : ℤ) (height depth : ℕ) (footprint : Finset (Site 2)) :
    Finset (Site 3) :=
  tailPrismCells (start + ((height - depth : ℕ) : ℤ)) depth footprint

/-- Full-height inputs off the hole and a prefix ending at its exact
bottom on the top-hole footprint. -/
def terminalTopPrefix (start : ℤ) (height depth : ℕ) (carrier footprint : Finset (Site 2)) :
    Finset (Site 3) :=
  tailPrismCells start height (carrier \ footprint) ∪ tailPrismCells start (height - depth) footprint

theorem terminalTopPrefix_partition (start : ℤ) (height depth : ℕ) (hd : depth ≤ height)
    (carrier footprint : Finset (Site 2)) (hfoot : footprint ⊆ carrier) :
    Disjoint (terminalTopPrefix start height depth carrier footprint)
      (terminalTopHole start height depth footprint) ∧
    terminalTopPrefix start height depth carrier footprint ∪ terminalTopHole start height depth footprint =
      tailPrismCells start height carrier := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    have hh := (mem_tailPrismCells _ _ _ u).mp hv
    rcases Finset.mem_union.mp hu with hU | hF
    · exact (Finset.mem_sdiff.mp ((mem_tailPrismCells _ _ _ u).mp hU).2.2).2 hh.2.2
    · have hp := (mem_tailPrismCells _ _ _ u).mp hF
      omega
  · ext u
    simp only [terminalTopPrefix, terminalTopHole, Finset.mem_union, mem_tailPrismCells, Finset.mem_sdiff]
    have he : ((height - depth : ℕ) : ℤ) + (depth : ℤ) = (height : ℤ) := by omega
    constructor
    · rintro ((⟨hl, hu, hb, _⟩ | ⟨hl, hu, hf⟩) | ⟨hl, hu, hf⟩)
      · exact ⟨hl, hu, hb⟩
      · exact ⟨hl, by omega, hfoot hf⟩
      · exact ⟨by omega, by omega, hfoot hf⟩
    · rintro ⟨hl, hu, hb⟩
      by_cases hf : (fun j => u j.succ) ∈ footprint
      · by_cases hp : u 0 < start + ((height - depth : ℕ) : ℤ)
        · exact Or.inl (Or.inr ⟨hl, hp, hf⟩)
        · exact Or.inr ⟨by omega, by omega, hf⟩
      · exact Or.inl (Or.inl ⟨hl, hu, hb, hf⟩)

def terminalTopIncoming {ι : Type*} (start : ℤ) (height : ℕ) (phasePatch : Finset (Site 2))
    (ports : Finset ι) (carrier footprint : ι → Finset (Site 2)) (depth : ι → ℕ) : Finset (Site 3) :=
  tailPrismCells start height phasePatch ∪ ports.biUnion (fun p =>
    terminalTopPrefix start height (depth p) (carrier p) (footprint p))

def terminalTopHoles {ι : Type*} (start : ℤ) (height : ℕ)
    (ports : Finset ι) (footprint : ι → Finset (Site 2)) (depth : ι → ℕ) : Finset (Site 3) :=
  ports.biUnion (fun p => terminalTopHole start height (depth p) (footprint p))

/-- The terminal input and the literal top holes partition the whole
prismatic reserved region, including the residue patch. -/
theorem terminalTopReserved_partition {ι : Type*} (start : ℤ) (height : ℕ)
    (phasePatch : Finset (Site 2)) (ports : Finset ι)
    (carrier footprint : ι → Finset (Site 2)) (depth : ι → ℕ)
    (hdepth : ∀ p ∈ ports, depth p ≤ height)
    (hfoot : ∀ p ∈ ports, footprint p ⊆ carrier p)
    (hdisj : (ports : Set ι).PairwiseDisjoint carrier)
    (hpatch : ∀ p ∈ ports, Disjoint phasePatch (carrier p)) :
    let input := terminalTopIncoming start height phasePatch ports carrier footprint depth
    let holes := terminalTopHoles start height ports footprint depth
    Disjoint input holes ∧ input ∪ holes =
      tailPrismCells start height (phasePatch ∪ ports.biUnion carrier) := by
  classical
  let input := terminalTopIncoming start height phasePatch ports carrier footprint depth
  let holes := terminalTopHoles start height ports footprint depth
  have hp (p : ι) (h : p ∈ ports) :=
    terminalTopPrefix_partition start height (depth p) (hdepth p h) (carrier p) (footprint p) (hfoot p h)
  have hprefix (p : ι) (h : p ∈ ports) {u : Site 3}
      (hu : u ∈ terminalTopPrefix start height (depth p) (carrier p) (footprint p)) :
      u ∈ tailPrismCells start height (carrier p) :=
    (hp p h).2 ▸ Finset.mem_union_left _ hu
  have hhole (p : ι) (h : p ∈ ports) {u : Site 3}
      (hu : u ∈ terminalTopHole start height (depth p) (footprint p)) :
      u ∈ tailPrismCells start height (carrier p) :=
    (hp p h).2 ▸ Finset.mem_union_right _ hu
  change Disjoint input holes ∧ input ∪ holes = _
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, hq, hqHole⟩ := Finset.mem_biUnion.mp hv
    have hqBase := (mem_tailPrismCells _ _ _ u).mp (hhole q hq hqHole)
    rcases Finset.mem_union.mp hu with huPatch | huPrefix
    · exact Finset.disjoint_left.mp (hpatch q hq)
        ((mem_tailPrismCells _ _ _ u).mp huPatch).2.2 hqBase.2.2
    · obtain ⟨p, hport, hpPrefix⟩ := Finset.mem_biUnion.mp huPrefix
      by_cases he : p = q
      · subst p
        exact Finset.disjoint_left.mp (hp q hq).1 hpPrefix hqHole
      · exact Finset.disjoint_left.mp (hdisj hport hq he)
          ((mem_tailPrismCells _ _ _ u).mp (hprefix p hport hpPrefix)).2.2 hqBase.2.2
  · ext u
    rw [mem_tailPrismCells]
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨hl, hh, hF⟩ := (mem_tailPrismCells _ _ _ u).mp hu
          exact ⟨hl, hh, Finset.mem_union_left _ hF⟩
        · obtain ⟨p, hport, hu⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨hl, hh, hF⟩ := (mem_tailPrismCells _ _ _ u).mp (hprefix p hport hu)
          exact ⟨hl, hh, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hport, hF⟩)⟩
      · obtain ⟨p, hport, hu⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨hl, hh, hF⟩ := (mem_tailPrismCells _ _ _ u).mp (hhole p hport hu)
        exact ⟨hl, hh, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hport, hF⟩)⟩
    · rintro ⟨hl, hh, hu⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hu⟩))
      · obtain ⟨p, hport, hF⟩ := Finset.mem_biUnion.mp hu
        have hpart : u ∈ terminalTopPrefix start height (depth p) (carrier p) (footprint p) ∪
            terminalTopHole start height (depth p) (footprint p) :=
          (hp p hport).2.symm ▸ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hF⟩)
        rcases Finset.mem_union.mp hpart with hprefix' | hhole'
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hport, hprefix'⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hport, hhole'⟩)

private theorem capPrismCells_biUnion {ι : Type*} (start : ℤ) (height : ℕ)
    (indices : Finset ι) (base : ι → Finset (Site 2)) :
    tailPrismCells start height (indices.biUnion base) =
      indices.biUnion (fun j => tailPrismCells start height (base j)) := by
  ext u
  simp only [mem_tailPrismCells, Finset.mem_biUnion]
  aesop

private theorem capPrismCells_sdiff (start : ℤ) (height : ℕ) (B R : Finset (Site 2)) :
    tailPrismCells start height (B \ R) = tailPrismCells start height B \ tailPrismCells start height R := by
  ext u
  simp only [mem_tailPrismCells, Finset.mem_sdiff]
  tauto

private theorem capPrismCells_disjoint (start : ℤ) (height : ℕ) {A B : Finset (Site 2)}
    (h : Disjoint A B) : Disjoint (tailPrismCells start height A) (tailPrismCells start height B) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp h ((mem_tailPrismCells _ _ _ u).mp hu).2.2
    ((mem_tailPrismCells _ _ _ u).mp hv).2.2

private theorem finiteRegionTiling_periodicCapPrism {P : Finset (Box 3)} (M cutoff : ℕ)
    (hfill : ∀ B : HalfOpenLatticeBox 3,
      (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) → FiniteRegionTiling P B.finsetCells)
    (start : ℤ) (height : ℕ) (ht : cutoff ≤ height) (B : HalfOpenLatticeBox 2)
    (hfat : ∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j)
    (hperiod : ∃ j, (M : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (tailPrismCells start height B.finsetCells) := by
  rw [tailPrismCells_box]
  apply hfill
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tailPrismBox] using (Int.ofNat_le.mpr ht)
    · simpa [tailPrismBox] using hfat j
  · obtain ⟨j, hj⟩ := hperiod
    exact ⟨j.succ, by simpa [tailPrismBox] using hj⟩





/-- Convert an exact filled planar background into the terminal gadget
with its prescribed holes and incoming state. -/
theorem terminalCap_assemble_from_background {P : Finset (Box 3)} {ι : Type*}
    (ports : Finset ι) (B Q : Finset (Site 2)) (carrier footprint : ι → Finset (Site 2))
    (depth : ι → ℕ) (hQ : Q ⊆ B) (hcar : ∀ p ∈ ports, carrier p ⊆ B)
    (hfoot : ∀ p ∈ ports, footprint p ⊆ carrier p)
    (hdisj : (ports : Set ι).PairwiseDisjoint carrier) (hpatch : ∀ p ∈ ports, Disjoint Q (carrier p))
    (start : ℤ) (height : ℕ) (hdepth : ∀ p ∈ ports, depth p ≤ height)
    (hbackground : FiniteRegionTiling P (tailPrismCells start height (B \ (Q ∪ ports.biUnion carrier)))) :
    let input := terminalTopIncoming start height Q ports carrier footprint depth
    let holes := terminalTopHoles start height ports footprint depth
    let cap := tailPrismCells start height B
    Disjoint input holes ∧ FiniteRegionTiling P (cap \ (input ∪ holes)) ∧
      finiteRegionCharge P input = finiteRegionCharge P cap - finiteRegionCharge P holes := by
  let input := terminalTopIncoming start height Q ports carrier footprint depth
  let holes := terminalTopHoles start height ports footprint depth
  let cap := tailPrismCells start height B
  obtain ⟨hIH, hpart⟩ := terminalTopReserved_partition start height Q ports carrier footprint depth
    hdepth hfoot hdisj hpatch
  change input ∪ holes = _ at hpart
  change Disjoint input holes ∧ FiniteRegionTiling P (cap \ (input ∪ holes)) ∧
    finiteRegionCharge P input = finiteRegionCharge P cap - finiteRegionCharge P holes
  have htiles : FiniteRegionTiling P (cap \ (input ∪ holes)) := by
    change FiniteRegionTiling P (tailPrismCells start height B \ (input ∪ holes))
    rwa [hpart, ← capPrismCells_sdiff]
  have hsub : input ∪ holes ⊆ cap := by
    rw [hpart]
    intro u hu
    obtain ⟨hl, hh, hBase⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    apply (mem_tailPrismCells _ _ _ u).mpr
    refine ⟨hl, hh, ?_⟩
    rcases Finset.mem_union.mp hBase with h | h
    · exact hQ h
    · obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp h
      exact hcar p hp he
  have hEq : finiteRegionCharge P cap = finiteRegionCharge P (input ∪ holes) := by
    have hzero := htiles.charge_eq_zero
    rw [finiteRegionCharge_sdiff_of_subset P _ _ hsub, sub_eq_zero] at hzero
    exact hzero
  rw [finiteRegionCharge_union P input holes hIH] at hEq
  exact ⟨hIH, htiles, eq_sub_of_add_eq hEq.symm⟩



/-- Choose the interior phase patch from the actual base residues. Its
widths are among the first `M` positive multiples of the macro side, and
all four surrounding margins are divisible by the period. -/
theorem exists_terminalCap_residuePatch (B : HalfOpenLatticeBox 2) (M macroSide minimum : ℕ)
    (hM : 0 < M) (ha : minimum ≤ macroSide)
    (hphase : Int.ModEq (M : ℤ) (macroSide : ℤ) 1)
    (hB : ∀ j, ((2 * (M * (minimum + 1)) + macroSide * M : ℕ) : ℤ) ≤ B.upper j - B.lower j) :
    ∃ Q : HalfOpenLatticeBox 2, Q.IsNestedIn B ∧
      (∀ j, ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ Q.upper j - Q.lower j = ((macroSide * n : ℕ) : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ Q.upper j - Q.lower j) ∧
      (∀ j, (minimum : ℤ) ≤ Q.lower j - B.lower j ∧ (M : ℤ) ∣ Q.lower j - B.lower j) ∧
      (∀ j, (minimum : ℤ) ≤ B.upper j - Q.upper j ∧ (M : ℤ) ∣ B.upper j - Q.upper j) := by
  let margin := M * (minimum + 1)
  have hMargin : (minimum : ℤ) ≤ (margin : ℤ) := by
    have h := Nat.mul_le_mul_right (minimum + 1) (show 1 ≤ M by omega)
    simp only [one_mul] at h
    exact_mod_cast ((Nat.le_succ minimum).trans h)
  have hMarginDvd : (M : ℤ) ∣ (margin : ℤ) := by
    exact_mod_cast (dvd_mul_right M (minimum + 1))
  have hRep (j : Fin 2) :
      ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ Int.ModEq (M : ℤ) (n : ℤ) (B.upper j - B.lower j) := by
    obtain ⟨z, hlo, hhi, hz, _⟩ := exists_residueCorrect_avoiding_endpoints ∅ 0 M 0
      1 (B.upper j - B.lower j) (by simp) hM
    simp only [endpointAvoidanceWidth, zero_mul, add_zero] at hhi
    let n := z.toNat
    have he : (n : ℤ) = z := Int.toNat_of_nonneg (by omega)
    exact ⟨n, by omega, by omega, he.symm ▸ hz⟩
  choose count hcountPos hcount hcountPhase using hRep
  let Q : HalfOpenLatticeBox 2 := ⟨fun j => B.lower j + (margin : ℤ),
    fun j => B.lower j + (margin : ℤ) + ((macroSide * count j : ℕ) : ℤ)⟩
  have hwidth (j : Fin 2) : Q.upper j - Q.lower j = ((macroSide * count j : ℕ) : ℤ) := by
    dsimp only [Q]
    omega
  have hQsize (j : Fin 2) : (minimum : ℤ) ≤ Q.upper j - Q.lower j := by
    rw [hwidth]
    exact_mod_cast ha.trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left macroSide (show 1 ≤ count j from hcountPos j))
  have hleft (j : Fin 2) : (minimum : ℤ) ≤ Q.lower j - B.lower j ∧
      (M : ℤ) ∣ Q.lower j - B.lower j := by
    have h : Q.lower j - B.lower j = (margin : ℤ) := by dsimp only [Q]; omega
    rw [h]
    exact ⟨hMargin, hMarginDvd⟩
  have hright (j : Fin 2) : (minimum : ℤ) ≤ B.upper j - Q.upper j ∧
      (M : ℤ) ∣ B.upper j - Q.upper j := by
    constructor
    · have hBox : ((2 * margin + macroSide * M : ℕ) : ℤ) ≤ B.upper j - B.lower j := hB j
      have hle : ((macroSide * count j : ℕ) : ℤ) ≤ ((macroSide * M : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left macroSide (hcount j)
      have htwo : ((2 * margin : ℕ) : ℤ) = 2 * (margin : ℤ) := by simp
      rw [Nat.cast_add, htwo] at hBox
      change (minimum : ℤ) ≤ B.upper j - (B.lower j + (margin : ℤ) + ((macroSide * count j : ℕ) : ℤ))
      omega
    · have hp : Int.ModEq (M : ℤ) ((macroSide * count j : ℕ) : ℤ) (count j : ℤ) := by
        simpa only [Nat.cast_mul, one_mul] using hphase.mul (Int.ModEq.refl (count j : ℤ))
      have hr := hp.trans (hcountPhase j)
      have he : B.upper j - Q.upper j =
          (B.upper j - B.lower j - ((macroSide * count j : ℕ) : ℤ)) - (margin : ℤ) := by
        dsimp only [Q]
        omega
      rw [he]
      exact dvd_sub hr.dvd hMarginDvd
  refine ⟨Q, ?_, fun j => ⟨count j, hcountPos j, hcount j, hwidth j⟩, hQsize, hleft, hright⟩
  intro j
  have h₁ := (hleft j).1
  have h₂ := hQsize j
  have h₃ := (hright j).1
  exact ⟨by omega, by omega, by omega⟩

/-- Each periodic arena around a prepared top carrier fills positively
through the full literal cap height. Its two base sides are periodic,
as are those of the retained carrier. -/
theorem TwoAxisCondition.exists_terminalCap_topArenaShell_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (B Q : HalfOpenLatticeBox 2), Q.IsNestedIn B →
      (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ j, (cutoff : ℤ) ≤ Q.upper j - Q.lower j ∧ (M : ℤ) ∣ Q.upper j - Q.lower j) →
      (∀ j, Q.lower j - B.lower j = 0 ∨ (cutoff : ℤ) ≤ Q.lower j - B.lower j) →
      (∀ j, B.upper j - Q.upper j = 0 ∨ (cutoff : ℤ) ≤ B.upper j - Q.upper j) →
      ∀ (start : ℤ) (height : ℕ), cutoff ≤ height →
        FiniteRegionTiling P (tailPrismCells start height (B.finsetCells \ Q.finsetCells)) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_neutral_shell_threshold_three M hM
  refine ⟨cutoff, fun B Q hn hfB hfQ hl hu start height ht => ?_⟩
  rw [capPrismCells_sdiff, tailPrismCells_box, tailPrismCells_box]
  apply hfill
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tailPrismBox]
    · simpa [tailPrismBox] using hn j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tailPrismBox] using (Int.ofNat_le.mpr ht)
    · simpa [tailPrismBox] using (hfB j).1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tailPrismBox] using (Int.ofNat_le.mpr ht)
    · simpa [tailPrismBox] using (hfQ j).1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tailPrismBox]
    · simpa [tailPrismBox] using hl j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tailPrismBox]
    · simpa [tailPrismBox] using hu j
  · exact ⟨1, 2, by decide, by simpa [tailPrismBox] using (hfQ 0).2,
      by simpa [tailPrismBox] using (hfB 1).2⟩

/-- A period-divisible preceding height contributes zero exact charge,
so the literal top cap has the charge of the entire box. -/
theorem TwoAxisCondition.terminalCap_charge_eq_whole_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 2) (hB : ∀ i, B.lower i ≤ B.upper i)
    (start : ℤ) (preceding height : ℕ) (hpreceding : M ∣ preceding) :
    finiteRegionCharge P (tailPrismCells (start + (preceding : ℤ)) height B.finsetCells) =
      finiteRegionCharge P (tailPrismCells start (preceding + height) B.finsetCells) := by
  let C := tailPrismBox start preceding B
  have hOrd (i : Fin 3) : C.lower i ≤ C.upper i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [C, tailPrismBox]
    · simpa [C, tailPrismBox] using hB j
  have hSide : latticeBoxSideLengths C 0 = preceding := by
    simp [C, tailPrismBox, latticeBoxSideLengths]
  have hCells : runGeometryCells C = C.finsetCells := by
    ext u
    rw [mem_runGeometryCells, HalfOpenLatticeBox.mem_finsetCells_iff]
  have hp := finiteRegionCharge_runGeometryBox P C.lower (latticeBoxSideLengths C)
  rw [runGeometryBox_sideLengths_eq C hOrd, hCells, rectangleCharge_eq_prod] at hp
  have hzero : geometricFactor (chargeCoordinate P (0 : Fin 3) : RectangleChargeRing P)
      (latticeBoxSideLengths C 0) = 0 := by
    obtain ⟨q, hq⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate P (0 : Fin 3) : RectangleChargeRing P) hpreceding
    rw [hSide, hq, hP.singleAxisCharge_eq_zero 0 M hM, zero_mul]
  have hz : finiteRegionCharge P (tailPrismCells start preceding B.finsetCells) = 0 := by
    rw [tailPrismCells_box]
    change finiteRegionCharge P C.finsetCells = 0
    rw [hp, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) hzero, mul_zero]
  obtain ⟨hd, hcover⟩ := tailPrismCells_append B.finsetCells start preceding height
  rw [← hcover, finiteRegionCharge_union _ _ _ hd, hz, zero_add]

/-- The periodic top room has an actual tileable grid background outside
the prepared aligned enclosures. The final grid cell retains the exact
room endpoint and its width is still period-divisible. -/
theorem TwoAxisCondition.exists_terminalCap_periodicRoom_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ {ι : Type} (ports : Finset ι) (B : HalfOpenLatticeBox 2) (mesh : ℕ)
      (lo hi : ι → Fin 2 → ℕ),
      0 < mesh → cutoff ≤ mesh → M ∣ mesh →
      (∀ i, (mesh : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) →
      (∀ p ∈ ports, ∀ i, lo p i ≤ regularBoxWidth B i / mesh) →
      (∀ p ∈ ports, ∀ i, hi p i ≤ regularBoxWidth B i / mesh) →
      ∀ (start : ℤ) (height : ℕ), cutoff ≤ height →
        FiniteRegionTiling P (tailPrismCells start height (B.finsetCells \
          ports.biUnion (fun p => (regularBoxEnclosure B mesh (lo p) (hi p)).finsetCells))) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, fun {ι} ports B mesh lo hi hmesh hmin hGridPeriod hB ⟨axis, hBPeriod⟩ hlo hhi
    start height ht => ?_⟩
  rw [← regularBackgroundCells_finsetCover B mesh hmesh hB ports lo hi hlo hhi,
    capPrismCells_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro j hj k hk hjk
    exact capPrismCells_disjoint start height
      (regularBoxCells_pairwiseDisjoint B mesh hmesh hB (Set.mem_univ j) (Set.mem_univ k) hjk)
  · intro k _
    apply finiteRegionTiling_periodicCapPrism M cutoff hfill start height ht
    · intro i
      exact (Int.ofNat_le.mpr hmin).trans (regularBoxCell_width B mesh hmesh k i).1
    · refine ⟨axis, ?_⟩
      have hd (j : ℕ) : (M : ℤ) ∣
          regularIntervalCut (B.lower axis) (regularBoxWidth B axis) mesh j - B.lower axis := by
        unfold regularIntervalCut
        split
        · rw [add_sub_cancel_left]
          exact_mod_cast dvd_mul_of_dvd_right hGridPeriod j
        · rw [add_sub_cancel_left, regularBoxWidth_cast B mesh hB axis]
          exact hBPeriod
      have he : (regularBoxCell B mesh k).upper axis - (regularBoxCell B mesh k).lower axis =
          (regularIntervalCut (B.lower axis) (regularBoxWidth B axis) mesh ((k axis).val + 1) - B.lower axis) -
          (regularIntervalCut (B.lower axis) (regularBoxWidth B axis) mesh (k axis).val - B.lower axis) := by
        dsimp only [regularBoxCell, regularBoxEnclosure]
        omega
      rw [he]
      exact dvd_sub (hd _) (hd _)

/-- Glue the outer room background and the filled annuli around the
prepared carriers, retaining precisely those carriers as holes. -/
theorem finiteRegionTiling_capRoom_assemble {P : Finset (Box 3)} {ι : Type*}
    (ports : Finset ι) (room : Finset (Site 2)) (arena carrier : ι → Finset (Site 2))
    (hdisj : (ports : Set ι).PairwiseDisjoint arena)
    (hArena : ∀ p ∈ ports, arena p ⊆ room) (hCarrier : ∀ p ∈ ports, carrier p ⊆ arena p)
    (start : ℤ) (height : ℕ)
    (hBackground : FiniteRegionTiling P (tailPrismCells start height (room \ ports.biUnion arena)))
    (hAnnuli : ∀ p ∈ ports, FiniteRegionTiling P (tailPrismCells start height (arena p \ carrier p))) :
    FiniteRegionTiling P (tailPrismCells start height (room \ ports.biUnion carrier)) := by
  classical
  let A := ports.biUnion arena
  let U := ports.biUnion carrier
  have hUA : U ⊆ A := by
    intro v hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨p, hp, hCarrier p hp hv⟩
  have hAB : A ⊆ room := by
    intro v hv
    obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact hArena p hp hv
  have hShell : ports.biUnion (fun p => arena p \ carrier p) = A \ U := by
    ext v
    constructor
    · intro hv
      obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, ha⟩, ?_⟩
      intro hv'
      obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv'
      by_cases he : p = q
      · subst q
        exact hc hvq
      · exact Finset.disjoint_left.mp (hdisj hp hq he) ha (hCarrier q hq hvq)
    · intro hv
      obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_sdiff.mpr
        ⟨hvp, fun hv' => hc (Finset.mem_biUnion.mpr ⟨p, hp, hv'⟩)⟩⟩
  have hLocal : FiniteRegionTiling P (tailPrismCells start height (A \ U)) := by
    rw [← hShell, capPrismCells_biUnion]
    apply FiniteRegionTiling.biUnion _ _ ?_ hAnnuli
    intro p hp q hq hne
    apply capPrismCells_disjoint start height
    apply Finset.disjoint_left.mpr
    intro v hvp hvq
    exact Finset.disjoint_left.mp (hdisj hp hq hne)
      (Finset.mem_sdiff.mp hvp).1 (Finset.mem_sdiff.mp hvq).1
  have hPrismSub {F G : Finset (Site 2)} (hFG : F ⊆ G) :
      tailPrismCells start height F ⊆ tailPrismCells start height G := by
    intro v hv
    obtain ⟨hl, hu, hf⟩ := (mem_tailPrismCells _ _ _ v).mp hv
    exact (mem_tailPrismCells _ _ _ v).mpr ⟨hl, hu, hFG hf⟩
  rw [capPrismCells_sdiff] at hBackground hLocal ⊢
  exact FiniteRegionTiling.union_shells (hPrismSub hUA) (hPrismSub hAB) hBackground hLocal



end ContinuousRectangleTilings


