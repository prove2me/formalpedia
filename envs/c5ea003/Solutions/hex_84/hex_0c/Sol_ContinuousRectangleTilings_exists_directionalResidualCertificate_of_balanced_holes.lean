-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_directionalResidualCertificate_of_balanced_holes
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:08:10.129008+00:00
-- url     : https://prove2.me/submissions/ff29bcf0-9794-4f1a-be27-496fc3a77c70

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Bounded private indices and coherent actual compact family placement

The component label is bounded before positions are chosen. The selected
placement retains its actual atomic stratum and all four literal signed
correction moves; summing those complete vectors keeps the signed source.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem finiteSupportIndex_injective {ι : Type*} (S : Finset ι) (bound : ℕ) (h : S.card ≤ bound) :
    Function.Injective (finiteSupportIndex S bound h) := by
  intro j k he
  apply (Fintype.equivFin ↥S).injective
  apply Fin.ext
  exact congrArg (fun a : Fin bound => a.val) he



namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}







end ActualPrivateCompactComponent





end ContinuousRectangleTilings

end

/-!
# Finite labelled directional residual certificates

Real carrier labels are injected into a fixed `Fin K` without changing
any literal hole, designated kind or residual site. The checked sum of
owner-fragment charges gives exactly zero residual charge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_directionalResidualCertificate_of_balanced_holes_p2mProof_fa6635ee40f1
    (P : Finset (Box 4)) (M : ℕ) (movie : Fin 4) (g0 K B0 G : ℕ)
    (ambient : HalfOpenLatticeBox 4) {ι : Type*} (S : Finset ι)
    (box : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie)
    (hcard : S.card ≤ K)
    (hadmissible : ∀ j ∈ S, DirectionalHoleAdmissible ambient (box j) movie M g0 B0 G (kind j))
    (hsep : (S : Set ι).Pairwise fun j k => (box j).SeparatedBy (box k) (G : ℤ))
    (hbalance : (∑ j ∈ S, finiteRegionCharge P (box j).finsetCells) = finiteRegionCharge P ambient.finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 K B0 G ambient
      (ambient.finsetCells \ S.biUnion (fun j => (box j).finsetCells))) := by
  let index : ↥S → Fin K := finiteSupportIndex S K hcard
  have hinj : Function.Injective index := finiteSupportIndex_injective S K hcard
  let holes : Finset (Fin K) := Finset.univ.image index
  let box' (h : Fin K) := if hex : ∃ j : ↥S, index j = h then box hex.choose.val else ambient
  let kind' (h : Fin K) := if hex : ∃ j : ↥S, index j = h then kind hex.choose.val else DirectionalHoleKind.bounded
  have hbox (j : ↥S) : box' (index j) = box j.val := by
    have hj : ∃ k : ↥S, index k = index j := ⟨j, rfl⟩
    dsimp only [box']
    rw [dif_pos hj]
    exact congrArg (fun k : ↥S => box k.val) (hinj hj.choose_spec)
  have hkind (j : ↥S) : kind' (index j) = kind j.val := by
    have hj : ∃ k : ↥S, index k = index j := ⟨j, rfl⟩
    dsimp only [kind']
    rw [dif_pos hj]
    exact congrArg (fun k : ↥S => kind k.val) (hinj hj.choose_spec)
  have hunion : holes.biUnion (fun h => (box' h).finsetCells) = S.biUnion (fun j => (box j).finsetCells) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
      rw [hbox] at hz
      exact Finset.mem_biUnion.mpr ⟨j.val, j.property, hz⟩
    · intro hz
      obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
      let j' : ↥S := ⟨j, hj⟩
      refine Finset.mem_biUnion.mpr ⟨index j', Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hbox]
      exact hz
  have hsub : S.biUnion (fun j => (box j).finsetCells) ⊆ ambient.finsetCells := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    exact (hadmissible j hj).nested.finsetCells_subset hz
  have hdisj : (S : Set ι).PairwiseDisjoint (fun j => (box j).finsetCells) := by
    intro j hj k hk hne
    exact (hsep hj hk hne).disjoint_finsetCells (Nat.cast_nonneg _)
  have hcharge : finiteRegionCharge P (S.biUnion (fun j => (box j).finsetCells)) = finiteRegionCharge P ambient.finsetCells := by
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion hdisj]
    exact hbalance
  refine ⟨{
    holes := holes
    box := box'
    kind := kind'
    admissible := ?_
    separated := ?_
    literal_residual := by rw [hunion]
    charge_zero := ?_ }⟩
  · intro h hh
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    rw [hbox, hkind]
    exact hadmissible j.val j.property
  · intro h hh k hk hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hbox, hbox]
    apply hsep j.property l.property
    intro he
    apply hne
    exact congrArg index (Subtype.ext he)
  · rw [finiteRegionCharge_sdiff_of_subset P _ _ hsub, hcharge, sub_self]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_directionalResidualCertificate_of_balanced_holes_p2mProof_fa6635ee40f1 := @ContinuousRectangleTilings.exists_directionalResidualCertificate_of_balanced_holes_p2mProof_fa6635ee40f1
