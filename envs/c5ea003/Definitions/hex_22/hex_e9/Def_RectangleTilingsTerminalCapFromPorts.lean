-- Prove2me | Definitions.hex_22.hex_e9.Def_RectangleTilingsTerminalCapFromPorts
-- name    : RectangleTilingsTerminalCapFromPorts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:01.661799+00:00
-- url     : https://prove2.me/theorems/22e98174-d8f6-5b02-ad7b-9b95213fc25f
-- title:
--   RectangleTilingsTerminalCapFromPorts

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
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid

/-!
# A positive terminal cap from the physical top ports

Construct the bounded residue patch, its upper-right periodic room, and
the aligned arenas around the literal top footprints. Fill the exterior
of each carrier and retain the exact incoming columns and physical holes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators















theorem terminalTopHoles_rebase {ι : Type*} (ports : Finset ι)
    (footprint : ι → Finset (Site 2)) (depth : ι → ℕ) (start : ℤ) (height total : ℕ)
    (hheight : height ≤ total) (hdepth : ∀ p ∈ ports, depth p ≤ height) :
    terminalTopHoles (start + ((total - height : ℕ) : ℤ)) height ports footprint depth =
      terminalTopHoles start total ports footprint depth := by
  have he (p : ι) (hp : p ∈ ports) :
      terminalTopHole (start + ((total - height : ℕ) : ℤ)) height (depth p) (footprint p) =
        terminalTopHole start total (depth p) (footprint p) := by
    unfold terminalTopHole
    have h := hdepth p hp
    congr 1
    omega
  ext v
  simp only [terminalTopHoles, Finset.mem_biUnion]
  exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, he p hp ▸ hv⟩, fun ⟨p, hp, hv⟩ => ⟨p, hp, (he p hp).symm ▸ hv⟩⟩



private theorem regularIntervalCut_macro (origin : ℤ) (a n k : ℕ) (ha : 0 < a) (hk : k ≤ n) :
    regularIntervalCut origin (a * n) a k = origin + ((k * a : ℕ) : ℤ) := by
  rw [regularIntervalCut, Nat.mul_div_cancel_left n ha]
  split
  · rfl
  · have he : k = n := by omega
    rw [he, Nat.mul_comm a n]

theorem regularBoxCell_width_of_macro_multiple {d : ℕ} (B : HalfOpenLatticeBox d)
    (a : ℕ) (ha : 0 < a)
    (hSide : ∀ i, ∃ n : ℕ, B.upper i - B.lower i = ((a * n : ℕ) : ℤ))
    (k : RegularBoxCellIndex B a) (i : Fin d) :
    (regularBoxCell B a k).upper i - (regularBoxCell B a k).lower i = (a : ℤ) := by
  obtain ⟨n, hSide⟩ := hSide i
  have hWidth : regularBoxWidth B i = a * n := by simp only [regularBoxWidth, hSide, Int.toNat_natCast]
  let r : ℕ := (k i).val
  have hk : r < regularBoxWidth B i / a := (k i).isLt
  rw [hWidth, Nat.mul_div_cancel_left n ha] at hk
  change regularIntervalCut (B.lower i) (regularBoxWidth B i) a (r + 1) -
    regularIntervalCut (B.lower i) (regularBoxWidth B i) a r = (a : ℤ)
  rw [hWidth, regularIntervalCut_macro _ _ _ _ ha (Nat.succ_le_of_lt hk),
    regularIntervalCut_macro _ _ _ _ ha hk.le, Nat.succ_mul, Nat.cast_add]
  omega

def terminalMacroType (footprint : Finset (Site 2)) (height depth : ℕ)
    (C : HalfOpenLatticeBox 2) : ℕ :=
  if C.finsetCells ⊆ footprint then height - depth else height

/-- Tile the incoming reserved region by its actual macro-particles.
Every macro square has one literal input type according to membership
in the top footprint. Each prism ends at the assigned input height. -/
theorem terminalTopPrefix_macroGrid (B : HalfOpenLatticeBox 2) (footprint : Finset (Site 2))
    (a height depth : ℕ) (ha : 0 < a) (hdepth : depth < height)
    (hFat : ∀ i, (a : ℤ) ≤ B.upper i - B.lower i)
    (hSide : ∀ i, ∃ n : ℕ, B.upper i - B.lower i = ((a * n : ℕ) : ℤ))
    (hF : footprint ⊆ B.finsetCells)
    (hWhole : ∀ k : RegularBoxCellIndex B a, ∀ v ∈ (regularBoxCell B a k).finsetCells,
      v ∈ footprint → (regularBoxCell B a k).finsetCells ⊆ footprint)
    (start : ℤ) :
    let cell := fun k : RegularBoxCellIndex B a => regularBoxCell B a k
    let kind := fun k => terminalMacroType footprint height depth (cell k)
    let prisms := fun k => tailPrismCells start (kind k) (cell k).finsetCells
    (∀ k i, (cell k).upper i - (cell k).lower i = (a : ℤ)) ∧
    (∀ k, 0 < kind k ∧ kind k ≤ height) ∧
    (∀ k, ((cell k).finsetCells ⊆ footprint ∧ kind k = height - depth) ∨
      (Disjoint (cell k).finsetCells footprint ∧ kind k = height)) ∧
    (Set.univ : Set (RegularBoxCellIndex B a)).PairwiseDisjoint prisms ∧
    (Finset.univ : Finset (RegularBoxCellIndex B a)).biUnion prisms =
      terminalTopPrefix start height depth B.finsetCells footprint := by
  classical
  let cell (k : RegularBoxCellIndex B a) := regularBoxCell B a k
  let kind (k : RegularBoxCellIndex B a) := terminalMacroType footprint height depth (cell k)
  let prisms (k : RegularBoxCellIndex B a) := tailPrismCells start (kind k) (cell k).finsetCells
  have hKind (k : RegularBoxCellIndex B a) :
      ((cell k).finsetCells ⊆ footprint ∧ kind k = height - depth) ∨
        (Disjoint (cell k).finsetCells footprint ∧ kind k = height) := by
    by_cases hin : (cell k).finsetCells ⊆ footprint
    · exact Or.inl ⟨hin, if_pos hin⟩
    · refine Or.inr ⟨Finset.disjoint_left.mpr ?_, if_neg hin⟩
      exact fun v hv hf => hin (hWhole k v hv hf)
  refine ⟨regularBoxCell_width_of_macro_multiple B a ha hSide, ?_, hKind, ?_, ?_⟩
  · intro k
    change 0 < kind k ∧ kind k ≤ height
    rcases hKind k with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]
      constructor <;> omega
    · rw [he]
      exact ⟨by omega, le_rfl⟩
  · intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hd := regularBoxCells_pairwiseDisjoint B a ha hFat (Set.mem_univ k) (Set.mem_univ l) hkl
    exact Finset.disjoint_left.mp hd ((mem_tailPrismCells _ _ _ u).mp hu).2.2
      ((mem_tailPrismCells _ _ _ u).mp hv).2.2
  · change (Finset.univ : Finset (RegularBoxCellIndex B a)).biUnion prisms =
      terminalTopPrefix start height depth B.finsetCells footprint
    ext u
    let v : Site 2 := fun i => u i.succ
    constructor
    · intro hu
      obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp huk
      rcases hKind k with ⟨hsub, he⟩ | ⟨hdisj, he⟩
      · exact Finset.mem_union_right _ ((mem_tailPrismCells _ _ _ u).mpr ⟨hl, he ▸ hh, hsub hv⟩)
      · have hvB := regularBoxCell_subset B a ha hFat k hv
        have hvF : v ∉ footprint := fun hF' => Finset.disjoint_left.mp hdisj hv hF'
        exact Finset.mem_union_left _ ((mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he ▸ hh, Finset.mem_sdiff.mpr ⟨hvB, hvF⟩⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hout | hin
      · obtain ⟨hl, hh, hv⟩ := (mem_tailPrismCells _ _ _ u).mp hout
        obtain ⟨hvB, hvF⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨k, hk, _⟩ := existsUnique_regularBoxCell B a ha hFat v hvB
        obtain ⟨_, he⟩ := (hKind k).resolve_left (fun h => hvF (h.1 hk))
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he.symm ▸ hh, hk⟩⟩
      · obtain ⟨hl, hh, hvF⟩ := (mem_tailPrismCells _ _ _ u).mp hin
        obtain ⟨k, hk, _⟩ := existsUnique_regularBoxCell B a ha hFat v (hF hvF)
        have hWhole' := hWhole k v hk hvF
        have he : kind k = height - depth := if_pos hWhole'
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (mem_tailPrismCells _ _ _ u).mpr
          ⟨hl, he.symm ▸ hh, hk⟩⟩









end ContinuousRectangleTilings


