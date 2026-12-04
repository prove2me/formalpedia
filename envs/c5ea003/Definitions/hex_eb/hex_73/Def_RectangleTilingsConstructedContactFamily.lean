-- Prove2me | Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
-- name    : RectangleTilingsConstructedContactFamily
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:45:53.246481+00:00
-- url     : https://prove2.me/theorems/eb73446b-23bd-591c-a1ab-5c2d840c9494
-- title:
--   RectangleTilingsConstructedContactFamily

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_ba.hex_42.Def_RectangleTilingsClippedCarrierWorkspaces
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_59.hex_79.Def_RectangleTilingsBottomCarrierTransfer
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual clipped work and local transfers for every physical carrier in a family. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.ConstructedContactFamily
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open DenseDispersalPlan RealizedParticleReplacement MultiDenseTransferChain ParticleParking
open OrientedCarrierTransfer ClippedCarrierWorkspaces
open scoped Classical

def normalizePacket {sizes : Box 2} (M : ℕ+) (packet : Packet sizes) : Packet sizes :=
  { packet with height := fun o => phaseHeight M (packet.height o) }

theorem packet_boundary_height {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (ha : 0 < a) (o : Offset sizes) :
    (packet.boundary a ha).height (macroCellAnchor packet.origin a o) = packet.height o :=
  Boundary.ofIndexed_height a packet.occupied (macroAnchorEmbedding packet.origin a ha sizes) packet.height
    (fun {_} _ {_} _ hne => macroGridCells_pairwiseDisjoint packet.origin a ha sizes trivial trivial hne) o

theorem physical_normalized_phase {sizes : Box 2} (M : ℕ+) (packet : Packet sizes) (a : ℕ) (ha : 0 < a) :
    PhaseMatched (M : ℕ) (packet.boundary a ha) ((normalizePacket M packet).boundary a ha) := by
  refine ⟨rfl, ?_⟩
  intro p hp
  obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hp
  change (packet.boundary a ha).height (macroCellAnchor packet.origin a o) ≡
    ((normalizePacket M packet).boundary a ha).height (macroCellAnchor packet.origin a o) [MOD (M : ℕ)]
  have h₁ : (packet.boundary a ha).height (macroCellAnchor packet.origin a o) = packet.height o :=
    packet_boundary_height packet a ha o
  have h₂ : ((normalizePacket M packet).boundary a ha).height (macroCellAnchor packet.origin a o) =
      phaseHeight M (packet.height o) := packet_boundary_height (normalizePacket M packet) a ha o
  rw [h₁, h₂]
  exact phaseHeight_modEq M (packet.height o)

def escapeBudget (a M g S B₀ : ℕ) : ℕ :=
  B₀ + max (max a S + a + M) (g + a + M)

def workBudget (B a M g S B₀ : ℕ) : ℕ :=
  max (BottomCarrierTransfer.workWidth B (escapeBudget a M g S B₀) M S g B₀ a)
    (escapeBudget a M g S B₀ + g)

theorem escapeWidth_le {sizes : Box 2} (a M g S B₀ : ℕ)
    (hs : ∀ j, a * (sizes j : ℕ) ≤ B₀) (j : Fin 2) :
    escapeWidth a M g S sizes j ≤ escapeBudget a M g S B₀ := by
  unfold escapeWidth escapeBudget
  split_ifs
  · exact Nat.add_le_add (hs j) (Nat.le_max_left _ _)
  · exact Nat.add_le_add (hs j) (Nat.le_max_right _ _)

theorem workBudget_ge_side (B a M g S B₀ : ℕ) : B₀ ≤ workBudget B a M g S B₀ :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_max_right _ _))

theorem AmbientContact.of_boundaryMargin {a C g : ℕ} {base : HalfOpenLatticeBox 2} {p : Site 2}
    (hCg : C ≤ g) (h : BoundaryMargin a g base p) : AmbientContact C base (square a p) := by
  have hCg' : (C : ℤ) ≤ g := by exact_mod_cast hCg
  have hm : BoxMargin C base (square a p) := by
    intro j
    have hj := h j
    change base.lower j + (C : ℤ) ≤ p j ∧ p j + (a : ℤ) + C ≤ base.upper j
    constructor <;> omega
  exact AmbientContact.of_margin hm (fun _ => le_add_of_nonneg_right (Int.natCast_nonneg _))

theorem global_margin_of_nested {a g : ℕ} {ambient work : HalfOpenLatticeBox 2} {p : Site 2}
    (hn : work.IsNestedIn ambient) (h : BoundaryMargin a g work p) : BoundaryMargin a g ambient p := by
  intro j
  have hw := hn j
  have hp := h j
  constructor <;> omega

/-- Select all real clipped work rectangles, normalize the physical
heights, and construct every actual oriented gather/disperse transfer.
The width and clearance budgets are uniform over all packet positions. -/
theorem exists_contactFamilyLayout_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {ι : Type} [Fintype ι] (sizes : ι → Box 2) (packet : ∀ j, Packet (sizes j))
      (base : HalfOpenLatticeBox 2) (a C g S B B₀ : ℕ) (ha : 0 < a),
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → a ≤ B₀ →
      (∀ j, 0 < (packet j).occupied.card ∧ (packet j).occupied.card ≤ B) →
      (∀ j k, a * (sizes j k : ℕ) ≤ B₀) →
      (∀ j, AmbientContact C base ((packet j).carrier a)) →
      (∀ i j, i ≠ j → ((packet i).carrier a).SeparatedBy ((packet j).carrier a)
        (((S + 2 * (workBudget B a (M : ℕ) g S B₀ + C) : ℕ) : ℤ))) →
      (∀ k, ((2 * workBudget B a (M : ℕ) g S B₀ : ℕ) : ℤ) ≤ base.upper k - base.lower k) →
      ∃ L : ContactFamilyLayout ι P M a C S B (B * (28 * (M : ℕ))) base,
        (∀ j, PhaseMatched (M : ℕ) ((packet j).boundary a ha) (L.transfer j).dense) ∧
        (∀ j k, (workBudget B a (M : ℕ) g S B₀ : ℤ) ≤ (L.work j).upper k - (L.work j).lower k ∧
          (L.work j).upper k - (L.work j).lower k ≤ ((workBudget B a (M : ℕ) g S B₀ + C : ℕ) : ℤ)) ∧
        (∀ j, (L.transfer j).duration = (packet j).occupied.card * (28 * (M : ℕ))) ∧
        (∀ j u, u ∈ (L.transfer j).sparse.anchors → BoundaryMargin a g base u) ∧
        (∀ j, ((packet j).carrier a).IsNestedIn (L.work j)) := by
  obtain ⟨C₀, hC₀, htransfer⟩ := exists_oriented_transfer_uniform_threshold hP
  refine ⟨C₀, hC₀, ?_⟩
  intro M hM ι inst sizes packet base a C g S B B₀ ha hC₀C hCM hCa hg hgS hIso haB hCount hSize hContact hSeparated hBase
  let W := workBudget B a (M : ℕ) g S B₀
  let T₀ := escapeBudget a (M : ℕ) g S B₀
  have hB₀W : B₀ ≤ W := workBudget_ge_side B a (M : ℕ) g S B₀
  have hCg : C ≤ g := by omega
  have hAlloc (j : ι) : Nonempty (WorkAllocation C W base ((packet j).carrier a)) := by
    apply exists_workAllocation base ((packet j).carrier a) (hContact j) ?_ hBase
    intro k
    change (packet j).origin k + ((a * (sizes j k : ℕ) : ℕ) : ℤ) - (packet j).origin k ≤ (W : ℤ)
    have hs : ((a * (sizes j k : ℕ) : ℕ) : ℤ) ≤ W := by exact_mod_cast (hSize j k).trans hB₀W
    omega
  let allocation (j : ι) := Classical.choice (hAlloc j)
  let work := fun j => (allocation j).work
  let normalized := fun j => normalizePacket M (packet j)
  have hEach (j : ι) : ∃ T : BoundaryTransfer P M (a := a) (work j).finsetCells,
      T.dense.Agrees ((normalized j).boundary a ha) ∧ ((packet j).carrier a).IsNestedIn (work j) ∧
      ParkingProperties M g S B (work j) T.sparse ∧
      T.duration = (packet j).occupied.card * (28 * (M : ℕ)) ∧ 0 < T.duration ∧ T.duration ≤ B * (28 * (M : ℕ)) := by
    exact htransfer M hM (normalized j) (work j) (cornerAxes (allocation j).flip) a g S B T₀ B₀ ha
      (hC₀C.trans hCM) (hC₀C.trans hCa) ((Nat.mul_le_mul_left 6 hC₀C).trans hg) hgS hIso
      (hCount j).2 (haB.trans (Nat.le_add_right _ _)) haB (escapeWidth_le a (M : ℕ) g S B₀ (hSize j))
      (hSize j) (fun o _ => phaseHeight_bounds M ((packet j).height o)) (hCount j).1
      ((allocation j).reflected_corner (normalized j)) (fun k => (allocation j).width k |>.1)
  choose transfer hDense hDenseNest hParking hDuration hDurationPos hDurationBound using hEach
  have hSparseMargin (j : ι) (u : Site 2) (hu : u ∈ (transfer j).sparse.anchors) : BoundaryMargin a g base u :=
    global_margin_of_nested (allocation j).nested ((hParking j).margin u hu)
  have hDenseHeight (j : ι) (u : Site 2) (hu : u ∈ (transfer j).dense.anchors) :
      (transfer j).dense.height u ≤ 2 * (M : ℕ) := by
    have hmu : u ∈ ((normalized j).boundary a ha).anchors := (hDense j).1 ▸ hu
    obtain ⟨o, ho, he⟩ := Finset.mem_map.mp hmu
    rw [(hDense j).2 u hu, ← he]
    change ((normalized j).boundary a ha).height (macroCellAnchor (packet j).origin a o) ≤ 2 * (M : ℕ)
    have hh : ((normalized j).boundary a ha).height (macroCellAnchor (packet j).origin a o) =
        phaseHeight M ((packet j).height o) := packet_boundary_height (normalized j) a ha o
    rw [hh]
    exact (phaseHeight_bounds M _).2.le
  have hDurationLower (j : ι) : 2 * (M : ℕ) ≤ (transfer j).duration := by
    rw [hDuration j]
    have hn := Nat.mul_le_mul_right (28 * (M : ℕ)) (show 1 ≤ (packet j).occupied.card from (hCount j).1)
    simp only [Nat.one_mul] at hn
    omega
  let L : ContactFamilyLayout ι P M a C S B (B * (28 * (M : ℕ))) base :=
    { work := work
      transfer := transfer
      origin := fun j => (packet j).origin
      sizes := sizes
      occupied := fun j => (packet j).occupied
      workContact := fun j => (allocation j).contact
      denseContact := hContact
      parkedContact := fun j u hu => AmbientContact.of_boundaryMargin hCg (hSparseMargin j u hu)
      workSeparated := fun i j hne => (allocation i).separated (allocation j) (hSeparated i j hne)
      denseNested := hDenseNest
      parkedNested := by
        intro j u hu
        have hm : BoxMargin g (work j) (square a u) := (hParking j).margin u hu
        exact hm.nested (fun _ => le_add_of_nonneg_right (Int.natCast_nonneg _))
      parkedSeparated := fun j => (hParking j).separated
      denseFootprints := by
        intro j
        unfold Boundary.footprints
        rw [(hDense j).1]
        exact Boundary.macroSubset_footprints (packet j).origin a ha (sizes j) (packet j).occupied (normalized j).height
      parkedCount := fun j => (hParking j).count
      heightBound := fun j u => ⟨hDenseHeight j u, fun hu => ((hParking j).heights u hu).2.le⟩
      duration := fun j => ⟨hDurationLower j, hDurationBound j⟩ }
  refine ⟨L, ?_, (fun j k => (allocation j).width k), hDuration, hSparseMargin, hDenseNest⟩
  intro j
  exact (physical_normalized_phase M (packet j) a ha).trans (phase_symm ((hDense j).phaseMatched _))

end ContinuousRectangleTilings.ConstructedContactFamily


