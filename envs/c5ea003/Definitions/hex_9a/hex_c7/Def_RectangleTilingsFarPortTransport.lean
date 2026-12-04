-- Prove2me | Definitions.hex_9a.hex_c7.Def_RectangleTilingsFarPortTransport
-- name    : RectangleTilingsFarPortTransport
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:15.572484+00:00
-- url     : https://prove2.me/theorems/9ac75297-4453-5ca9-ad4f-bd1b71e374c9
-- title:
--   RectangleTilingsFarPortTransport

import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.Find
import Definitions.hex_26.hex_1a.Def_RectangleTilingsPortParkingMovie
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_99.hex_39.Def_RectangleTilingsFarPortParking
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Move emitted particles to reserved far parking through positive stages. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours ParticleParking SparseContextTransport

private theorem disjoint_of_anchor_clear {a S : ℕ} (A B : Boundary a)
    (h : ∀ u ∈ A.anchors, ∀ v ∈ B.anchors, (square a u).SeparatedBy (square a v) (S : ℤ)) :
    Disjoint A.footprints B.footprints := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp ((h u hu v hv).disjoint_finsetCells (by positivity)) hx hy

/-- Move an actual sparse event output while the old parked particles
wait. The new sites avoid every work box in the remaining schedule. -/
theorem exists_farPortTransport_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {ι : Type*} (a g S Q N F W farGap : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
        (old new : Boundary a) (forbidden : Finset ι) (O : ι → HalfOpenLatticeBox 2),
      C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → S ≤ farGap → a ≤ W →
      isolation (Q + N) (M : ℕ) a a g ≤ (S : ℤ) →
      old.anchors.card ≤ Q → new.anchors.card ≤ N → 0 < new.anchors.card → forbidden.card ≤ F →
      (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ x ∈ old.anchors, old.height x ≤ 20 * (M : ℕ)) →
      (∀ x ∈ new.anchors, (M : ℕ) ≤ new.height x ∧ new.height x < 2 * (M : ℕ)) →
      (∀ x ∈ old.anchors, BoundaryMargin a g base x) →
      (∀ x ∈ new.anchors, BoundaryMargin a g base x) →
      (∀ x ∈ old.anchors, ∀ y ∈ old.anchors, x ≠ y →
        (square a x).SeparatedBy (square a y) (S : ℤ)) →
      (∀ x ∈ new.anchors, ∀ y ∈ new.anchors, x ≠ y →
        (square a x).SeparatedBy (square a y) (S : ℤ)) →
      (∀ x ∈ new.anchors, ∀ y ∈ old.anchors, (square a x).SeparatedBy (square a y) (S : ℤ)) →
      (∀ j, (ParticleParking.threshold (F + Q) N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth Q N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ far : Boundary a,
        far.anchors.card = new.anchors.card ∧ far.inventory M = new.inventory M ∧
        (∀ x ∈ far.anchors, (M : ℕ) ≤ far.height x ∧ far.height x < 2 * (M : ℕ)) ∧
        (∀ x ∈ far.anchors, BoundaryMargin a farGap base x) ∧
        (∀ x ∈ far.anchors, ∀ t ∈ forbidden, (square a x).SeparatedBy (O t) (farGap : ℤ)) ∧
        (∀ x ∈ far.anchors, ∀ y ∈ far.anchors, x ≠ y →
          (square a x).SeparatedBy (square a y) (farGap : ℤ)) ∧
        (∀ x ∈ far.anchors, ∀ y ∈ old.anchors, (square a x).SeparatedBy (square a y) (farGap : ℤ)) ∧
        ∃ (hOldNew : Disjoint old.footprints new.footprints)
          (hOldFar : Disjoint old.footprints far.footprints),
          let H := (2 * new.anchors.card) * (20 * (M : ℕ))
          (M : ℕ) ∣ H ∧ H ≤ 40 * N * (M : ℕ) ∧
          ∀ start : ℤ, ∃ U : Boundary a,
            PositiveBoundaryStage P base.finsetCells (old.append new hOldNew) U ∅ start H ∧
            PhaseMatched (M : ℕ) U (old.append far hOldFar) := by
  obtain ⟨C, hC, hMove⟩ := exists_boundary_transport_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι a g S Q N F W farGap ha base old new forbidden O hMC hCa hg hgS hSfar haW hIso
    hQ hN hNew hF hO hOld hType hOldM hNewM hOldS hNewS hCross hRoom hWide
  let I := forbidden.disjSum old.anchors
  let avoid : ι ⊕ Site 2 → HalfOpenLatticeBox 2 := Sum.elim O (square a)
  have hI : I.card ≤ F + Q := by
    rw [Finset.card_disjSum]
    exact Nat.add_le_add hF hQ
  have hWidths (j : ι ⊕ Site 2) (hj : j ∈ I) (i : Fin 2) :
      (avoid j).upper i - (avoid j).lower i ≤ (W : ℤ) := by
    cases j with
    | inl t => exact hO t (Finset.inl_mem_disjSum.mp hj) i
    | inr x => simpa [avoid, square] using Int.ofNat_le.mpr haW
  obtain ⟨far, hn, hi, hh, hm, hf, hs⟩ :=
    exists_farPortParking new M ha base I avoid (F + Q) N W farGap haW hI hN hWidths hRoom
  have hSF : (S : ℤ) ≤ farGap := by exact_mod_cast hSfar
  have hFar (x : Site 2) (hx : x ∈ far.anchors) (y : Site 2) (hy : y ∈ old.anchors) :
      (square a x).SeparatedBy (square a y) (farGap : ℤ) :=
    hf x hx (Sum.inr y) (Finset.inr_mem_disjSum.mpr hy)
  have hFarM (x : Site 2) (hx : x ∈ far.anchors) : BoundaryMargin a g base x := by
    intro j
    have h := hm x hx j
    change base.lower j + (farGap : ℤ) ≤ x j ∧ x j + (a : ℤ) + farGap ≤ base.upper j at h
    change base.lower j + (g : ℤ) ≤ x j ∧ x j + (a : ℤ) + g ≤ base.upper j
    have hh : (g : ℤ) ≤ S := by exact_mod_cast hgS
    exact ⟨by omega, by omega⟩
  have hFarType (x : Site 2) (hx : x ∈ far.anchors) :
      (M : ℕ) ≤ far.height x ∧ far.height x < 2 * (M : ℕ) := by
    obtain ⟨y, hy, he⟩ := hh x hx
    rw [he]
    exact hType y hy
  have hOldNew : Disjoint old.footprints new.footprints :=
    (disjoint_of_anchor_clear new old hCross).symm
  have hOldFar : Disjoint old.footprints far.footprints :=
    (disjoint_of_anchor_clear far old hFar).symm
  refine ⟨far, hn, hi, hFarType, hm, ?_, hs, hFar, hOldNew, hOldFar, ?_, ?_, ?_⟩
  · exact fun x hx t ht => hf x hx (Sum.inl t) (Finset.inl_mem_disjSum.mpr ht)
  · exact dvd_mul_of_dvd_right (dvd_mul_left (M : ℕ) 20) _
  · calc
      _ = 40 * new.anchors.card * (M : ℕ) := by ring
      _ ≤ 40 * N * (M : ℕ) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hN)
  · intro start
    obtain ⟨U, hStage, hPhase, _, _⟩ :=
      hMove M hM a S g Q N ha base old new far hOldNew hOldFar hMC hCa hg hgS hIso
        hQ hN hNewS (fun x hx y hy hne => (hs x hx y hy hne).lower_gap hSF)
        hCross (fun x hx y hy => (hFar x hx y hy).lower_gap hSF)
        hNewM hFarM hOldS hOldM hOld hType hFarType hi.symm hNew hWide start
    exact ⟨U, hStage, hPhase⟩

end ContinuousRectangleTilings


