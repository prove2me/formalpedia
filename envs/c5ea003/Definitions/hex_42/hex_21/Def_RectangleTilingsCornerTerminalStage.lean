-- Prove2me | Definitions.hex_42.hex_21.Def_RectangleTilingsCornerTerminalStage
-- name    : RectangleTilingsCornerTerminalStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:04.618878+00:00
-- url     : https://prove2.me/theorems/4221345b-169e-5d01-95c9-052797176f36
-- title:
--   RectangleTilingsCornerTerminalStage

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
import Definitions.hex_fe.hex_73.Def_RectangleTilingsTerminalDensePackets
import Definitions.hex_0c.hex_08.Def_RectangleTilingsTerminalBoundaryStage
import Definitions.hex_84.hex_3f.Def_RectangleTilingsTerminalCornerBackground
import Definitions.hex_d5.hex_2a.Def_RectangleTilingsTerminalPackedCarrier
import Definitions.hex_78.hex_02.Def_RectangleTilingsTerminalCornerPatch
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_22.hex_e9.Def_RectangleTilingsTerminalCapFromPorts
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The literal positive cap for physical top ports with arbitrary boundary contacts. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open ParticleBoundaryStages SparseDetours TypedParticle

def cornerTerminalWidth (N M a K mesh protect : ℕ) : ℕ :=
  max (2 * (a * K) + 2 * mesh) (cornerPatchWidth N M a mesh (a * K) protect)

/-- A terminal cap with bounded height and genuine macro arrays. It
keeps all prescribed top footprints and both endpoint levels literally. -/
theorem TwoAxisCondition.exists_cornerTerminalStage_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, 0 < cutoff ∧ ∀ {ι : Type} (T : Finset ι) (B : HalfOpenLatticeBox 2)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (a mesh protect K N maxDepth : ℕ) (ha : 0 < a),
      cutoff ≤ mesh → mesh ≤ a → mesh ≤ protect → (M : ℕ) ∣ mesh → 0 < K → (M : ℕ) ∣ K →
      Nat.ModEq (M : ℕ) a 1 → T.card ≤ N →
      (∀ j, (cornerTerminalWidth N M a K mesh protect : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ T, (F p).IsNestedIn B) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      (∀ p ∈ T, ∀ j, (F p).lower j = B.lower j ∨ (mesh : ℤ) ≤ (F p).lower j - B.lower j) →
      (∀ p ∈ T, ∀ j, (F p).upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - (F p).upper j) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (F p).SeparatedBy (F q)
        (2 * ((a * K : ℕ) : ℤ) + (max protect (6 * mesh) : ℕ))) →
      (∀ p ∈ T, depth p ≤ maxDepth) →
      ∀ (start : ℤ) (total : ℕ), start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      cutoff + maxDepth + (M : ℕ) ≤ total →
      ∃ (t : ℕ) (Q : HalfOpenLatticeBox 2) (H : ι → HalfOpenLatticeBox 2)
        (sizes : Option ↥T → Box 2) (S : Boundary a),
        cutoff + maxDepth ≤ t ∧ t < cutoff + maxDepth + (M : ℕ) ∧ t ≤ total ∧ (M : ℕ) ∣ total - t ∧
        Q.IsNestedIn B ∧ (∀ p ∈ T, (F p).IsNestedIn (H p) ∧ (H p).IsNestedIn B) ∧
        (∀ j, ∃ n : ℕ, 0 < n ∧ n ≤ (M : ℕ) ∧ Q.upper j - Q.lower j = ((a * n : ℕ) : ℤ)) ∧
        (∀ p ∈ T, ∀ j, (H p).upper j - (H p).lower j = ((a * K : ℕ) : ℤ)) ∧
        (∀ p ∈ T, ∀ j, (H p).upper j + (protect : ℤ) ≤ Q.lower j ∨
          Q.upper j + (protect : ℤ) ≤ (H p).lower j) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (H p).SeparatedBy (H q) (max protect (6 * mesh) : ℕ)) ∧
        (∀ j, (mesh : ℤ) ≤ Q.lower j - B.lower j ∧ (mesh : ℤ) ≤ B.upper j - Q.upper j) ∧
        (∀ p ∈ T, ∀ j, ((H p).lower j = B.lower j ∨ (mesh : ℤ) ≤ (H p).lower j - B.lower j) ∧
          ((H p).upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - (H p).upper j)) ∧
        let capStart := start + ((total - t : ℕ) : ℤ)
        let holes := terminalTopHoles start total T (fun p => (F p).finsetCells) depth
        let incoming := terminalTopIncoming capStart t Q.finsetCells T (fun p => (H p).finsetCells)
          (fun p => (F p).finsetCells) depth
        let host := terminalFamilyHost (T := T) Q H
        let localPacket p := terminalDensePacket (host p).lower a ha (sizes p)
          (terminalFamilyFoot (fun q => (F q).finsetCells) p) t (terminalFamilyDepth depth p)
        (∀ p, host p = macroGridBox (host p).lower a (sizes p)) ∧
        S.anchors = (Finset.univ : Finset (Option ↥T)).biUnion (fun p => (localPacket p).anchors) ∧
        (∀ p, ∀ u ∈ (localPacket p).anchors, S.height u = (localPacket p).height u) ∧
        capStart ≡ 0 [ZMOD ((M : ℕ) : ℤ)] ∧ S.prefix capStart = incoming ∧
        PositiveBoundaryStage P B.finsetCells S (Boundary.empty a) holes capStart t ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
          finiteRegionCharge P (tailPrismCells start total B.finsetCells) - finiteRegionCharge P holes := by
  classical
  obtain ⟨cutoff, hcut, hBackground⟩ := hP.exists_terminalCornerBackground_three M hM
  refine ⟨cutoff, hcut, ?_⟩
  intro ι T B F depth a mesh protect K N maxDepth ha hMesh hma hMP hMd hK hKd hA hN hB hF hFSize hFLo hFHi hFSep
    hDepth start total hStart hTotal
  have hf (j : Fin 2) :
      2 * ((a * K : ℕ) : ℤ) + 2 * (mesh : ℤ) ≤ B.upper j - B.lower j := by
    have hh : ((2 * (a * K) + 2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j :=
      (Int.ofNat_le.mpr (le_max_left _ _)).trans (hB j)
    push_cast at hh ⊢
    exact hh
  have hp (p : ι) (ht : p ∈ T) := exists_terminalPackedCarrier B (F p) a K mesh ha (hF p ht)
    (hFSize p ht) hf (hFLo p ht) (hFHi p ht)
  choose H hNest₁ hNest₂ hWidth hLo hHi hPad hGrid _hCuts using hp
  let A (p : ι) := if ht : p ∈ T then H p ht else F p
  have hAeq (p : ι) (ht : p ∈ T) : A p = H p ht := dif_pos ht
  have hAF (p : ι) (ht : p ∈ T) : (F p).IsNestedIn (A p) ∧ (A p).IsNestedIn B := by
    rw [hAeq p ht]
    exact ⟨hNest₁ p ht, hNest₂ p ht⟩
  have hAWidth (p : ι) (ht : p ∈ T) (j : Fin 2) :
      (A p).upper j - (A p).lower j = ((a * K : ℕ) : ℤ) := by
    rw [hAeq p ht]
    exact hWidth p ht j
  have hASep (p : ι) (ht : p ∈ T) (q : ι) (hs : q ∈ T) (hne : p ≠ q) :
      (A p).SeparatedBy (A q) (max protect (6 * mesh) : ℕ) := by
    obtain ⟨j, h | h⟩ := hFSep p ht q hs hne
    all_goals
      refine ⟨j, ?_⟩
      rw [hAeq p ht, hAeq q hs]
      have hp := hPad p ht j
      have hq := hPad q hs j
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨Q, hQB, hQWidth, hQFat, hQLo, hQHi, hAvoid⟩ :=
    exists_terminalCornerResiduePatch B T A N M a mesh (a * K) protect hN M.pos hma
      (Int.natCast_modEq_iff.mpr hA) (fun p hp j => (hAWidth p hp j).le)
      (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hB j))
  have hDis : (T : Set ι).PairwiseDisjoint (fun p => (A p).finsetCells) := by
    intro p hp q hq hn
    exact (hASep p hp q hq hn).disjoint_finsetCells (by positivity)
  have hQDis (p : ι) (hp : p ∈ T) : Disjoint Q.finsetCells (A p).finsetCells := by
    apply HalfOpenLatticeBox.SeparatedBy.disjoint_finsetCells (gap := 0) _ le_rfl
    refine ⟨0, ?_⟩
    rcases hAvoid p hp 0 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨t, ht, htMax, htTotal, htDiv⟩ := exists_terminalCapHeight M cutoff maxDepth total M.pos hTotal
  let capStart := start + ((total - t : ℕ) : ℤ)
  let cells (p : ι) := (F p).finsetCells
  let holes := terminalTopHoles start total T cells depth
  let incoming := terminalTopIncoming capStart t Q.finsetCells T (fun p => (A p).finsetCells) cells depth
  have hDepth' (p : ι) (hp : p ∈ T) : depth p < t := by have := hDepth p hp; omega
  have hAThick (p : ι) (hp : p ∈ T) (j : Fin 2) :
      (cutoff : ℤ) ≤ (A p).upper j - (A p).lower j ∧
        ((M : ℕ) : ℤ) ∣ (A p).upper j - (A p).lower j := by
    rw [hAWidth p hp j]
    constructor
    · exact_mod_cast (hMesh.trans (hma.trans (by simpa using Nat.mul_le_mul_left a hK)))
    · exact_mod_cast dvd_mul_of_dvd_right hKd a
  have hBuild := hBackground B Q T A mesh hMesh hMd hQB hQFat hQLo hQHi
    (fun p hp => (hAF p hp).2) hAThick
    (fun p hp j => by rw [hAeq p hp]; exact hLo p hp j)
    (fun p hp j => by rw [hAeq p hp]; exact hHi p hp j)
    (fun p hp q hq hne => (hASep p hp q hq hne).lower_gap (by
      exact_mod_cast (le_max_right protect (6 * mesh))))
    (fun p hp j => (hAvoid p hp j).imp (fun h => by omega) (fun h => by omega))
    capStart t (by omega)
  let host := terminalFamilyHost (T := T) Q A
  let foot := terminalFamilyFoot (T := T) cells
  let dep := terminalFamilyDepth (T := T) depth
  let U : Finset (Option ↥T) := Finset.univ
  have hIWidth (p : Option ↥T) (j : Fin 2) :
      ∃ n : ℕ, 0 < n ∧ (host p).upper j - (host p).lower j = ((a * n : ℕ) : ℤ) := by
    cases p with
    | none => obtain ⟨n, hn, _, h⟩ := hQWidth j; exact ⟨n, hn, h⟩
    | some p => exact ⟨K, hK, hAWidth p.val p.property j⟩
  have hINest (p : Option ↥T) : (host p).finsetCells ⊆ B.finsetCells := by
    cases p with
    | none => exact hQB.finsetCells_subset
    | some p => exact (hAF p.val p.property).2.finsetCells_subset
  have hIFoot (p : Option ↥T) : foot p ⊆ (host p).finsetCells := by
    cases p with
    | none => exact Finset.empty_subset _
    | some p => exact (hAF p.val p.property).1.finsetCells_subset
  have hIDep (p : Option ↥T) : dep p < t := by
    cases p with
    | none => change 0 < t; omega
    | some p => exact hDepth' p.val p.property
  have hIWhole (p : Option ↥T) (k : RegularBoxCellIndex (host p) a)
      (v : Site 2) (hv : v ∈ (regularBoxCell (host p) a k).finsetCells) (hf : v ∈ foot p) :
      (regularBoxCell (host p) a k).finsetCells ⊆ foot p := by
    cases p with
    | none => exact (Finset.notMem_empty v hf).elim
    | some p =>
      have hgrid' : ∀ k : RegularBoxCellIndex (A p.val) a,
          ∀ v ∈ (regularBoxCell (A p.val) a k).finsetCells,
            v ∈ (F p.val).finsetCells → (regularBoxCell (A p.val) a k).finsetCells ⊆ (F p.val).finsetCells := by
        rw [hAeq p.val p.property]
        exact hGrid p.val p.property
      exact hgrid' k v hv hf
  have hIDis : (U : Set (Option ↥T)).PairwiseDisjoint (fun p => (host p).finsetCells) := by
    intro p _ q _ hpq
    cases p with
    | none =>
      cases q with
      | none => exact (hpq rfl).elim
      | some q => exact hQDis q.val q.property
    | some p =>
      cases q with
      | none => exact (hQDis p.val p.property).symm
      | some q => exact hDis p.property q.property (fun he => hpq (congrArg some (Subtype.ext he)))
  obtain ⟨sizes, S, hSize, hAnchors, hTypes, hFit, hPrefixes⟩ := exists_terminalDenseFamily
    U B host foot a ha dep t hIWidth (fun p _ => hINest p) (fun p _ => hIFoot p)
    (fun p _ => hIDep p) (fun p _ => hIWhole p) hIDis
  have hPrefix : S.prefix capStart = incoming := by
    rw [hPrefixes capStart]
    exact (terminalTopIncoming_eq_familyUnion T Q A cells depth capStart t).symm
  have hHoleEq : terminalTopHoles capStart t T cells depth = holes :=
    terminalTopHoles_rebase T cells depth start t total htTotal (fun p hp => (hDepth' p hp).le)
  obtain ⟨hSep, hTile, hQCharge⟩ := terminalCap_assemble_from_background T B.finsetCells Q.finsetCells
    (fun p => (A p).finsetCells) cells depth hQB.finsetCells_subset
    (fun p hp => (hAF p hp).2.finsetCells_subset) (fun p hp => (hAF p hp).1.finsetCells_subset)
    hDis hQDis capStart t (fun p hp => (hDepth' p hp).le) hBuild
  rw [hHoleEq] at hSep hTile hQCharge
  have hHoleSub : holes ⊆ tailPrismCells capStart t B.finsetCells := by
    rw [← hHoleEq]
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hlo, hhi, hpf⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    have hc : ((t - depth p : ℕ) : ℤ) = (t : ℤ) - (depth p : ℤ) :=
      Nat.cast_sub (hDepth' p hp).le
    exact (mem_tailPrismCells _ _ _ u).mpr
      ⟨by omega, by omega, (hF p hp).finsetCells_subset hpf⟩
  have hphase : capStart ≡ 0 [ZMOD ((M : ℕ) : ℤ)] := by
    have hDiv : ((M : ℕ) : ℤ) ∣ ((total - t : ℕ) : ℤ) := by exact_mod_cast htDiv
    simpa only [capStart, add_zero] using hStart.add (Int.modEq_zero_iff_dvd.mpr hDiv)
  have hInv : Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (S.prefix capStart) :=
    bottomPortBoundary_inventory_charge hP M hM S.anchors (square a) S.height capStart hA hphase S rfl
  have hOrder (j : Fin 2) : B.lower j ≤ B.upper j := (hQB j).1.trans ((hQB j).2.1.trans (hQB j).2.2)
  have hCharge := hP.terminalCap_charge_eq_whole_three M hM B hOrder start (total - t) htDiv (height := t)
  have hSum : total - t + t = total := by omega
  change finiteRegionCharge P (tailPrismCells capStart t B.finsetCells) = _ at hCharge
  rw [hSum] at hCharge
  refine ⟨t, Q, A, sizes, S, ht, htMax, htTotal, htDiv, hQB, hAF, hQWidth, hAWidth, hAvoid, hASep,
    (fun j => ⟨(hQLo j).1, (hQHi j).1⟩), ?_, hSize, hAnchors, (fun p => hTypes p (Finset.mem_univ _)),
    hphase, hPrefix, terminalBoundaryStage_of_terminalCap B capStart S incoming holes hFit hPrefix hHoleSub
      hSep hTile, ?_⟩
  · intro p hp j
    rw [hAeq p hp]
    exact ⟨hLo p hp j, hHi p hp j⟩
  · rw [hInv, hPrefix, hQCharge, hCharge]

end ContinuousRectangleTilings


