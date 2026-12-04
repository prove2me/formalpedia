-- Prove2me | solution 1 for ContinuousRectangleTilings.BoundedActualRunPacketChoice.owner_fragment_widths
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:07:10.659767+00:00
-- url     : https://prove2.me/submissions/6321d39f-f0e7-4be3-af50-2850865dfc92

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
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies

/-!
# Literal owner intersections of placed face-run packets

A packet box meets only its two actual face owners. Its designated run
interval is unchanged in either owner. The face depth and transverse
width metadata give the fixed physical minimum in every nonempty fragment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem FitsOrientedSharedFace.negative_fragment_width {d : ℕ}
    {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (h : FitsOrientedSharedFace D E face level B)
    (hcross : B.lower face ≤ level ∧ level ≤ B.upper face) (i : Fin d) :
    (literalBoxIntersection B D).upper i - (literalBoxIntersection B D).lower i =
      if i = face then level - B.lower face else B.upper i - B.lower i := by
  change min (B.upper i) (D.upper i) - max (B.lower i) (D.lower i) = _
  by_cases hi : i = face
  · subst i
    rw [h.negative_face, min_eq_right hcross.2, max_eq_left h.negative_room, if_pos rfl]
  · have ht := h.tangent i hi
    rw [min_eq_left (ht.2.trans (min_le_left _ _)),
      max_eq_left ((le_max_left _ _).trans ht.1), if_neg hi]

theorem FitsOrientedSharedFace.positive_fragment_width {d : ℕ}
    {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (h : FitsOrientedSharedFace D E face level B)
    (hcross : B.lower face ≤ level ∧ level ≤ B.upper face) (i : Fin d) :
    (literalBoxIntersection B E).upper i - (literalBoxIntersection B E).lower i =
      if i = face then B.upper face - level else B.upper i - B.lower i := by
  change min (B.upper i) (E.upper i) - max (B.lower i) (E.lower i) = _
  by_cases hi : i = face
  · subst i
    rw [h.positive_face, min_eq_left h.positive_room, max_eq_right hcross.1, if_pos rfl]
  · have ht := h.tangent i hi
    rw [min_eq_left (ht.2.trans (min_le_right _ _)),
      max_eq_left ((le_max_right _ _).trans ht.1), if_neg hi]

theorem FitsOrientedSharedFace.intersecting_actual_owner
    {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (h : FitsOrientedSharedFace D E face level B)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (owner : Site d) (hne : ∃ z, z ∈ B.cells ∧ z ∈ (F.boxAt x owner).cells) :
    F.boxAt x owner = D ∨ F.boxAt x owner = E := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have hz : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  by_cases hl : z face < level
  · obtain ⟨u, hu⟩ := hD
    have hm := (h.owner_cells hzB).1 hl
    rw [← hu] at hm
    exact Or.inl (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))
  · obtain ⟨u, hu⟩ := hE
    have hm := (h.owner_cells hzB).2 (by omega)
    rw [← hu] at hm
    exact Or.inr (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))

theorem BoundedActualRunPacketChoice.owner_fragment_widths_p2mProof_423630a8ad93
    {nearFactor gap minimum extent pitch clearance slot K g0 : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hg0 : 0 < g0) (hmin : g0 ≤ minimum) (hlong : (g0 : ℤ) ≤ finish - start)
    (k : Fin C.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (C.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    (∀ i, (g0 : ℤ) ≤
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i) ∧
    (∀ i ≠ run, (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤ 2 * (extent : ℤ)) ∧
    (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper run -
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower run = finish - start := by
  have hmin' : (g0 : ℤ) ≤ minimum := by exact_mod_cast hmin
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  have hdepth := C.face_depths k
  have hcross : (C.packet.packet.box k).lower C.face ≤ C.packet.center C.face ∧
      C.packet.center C.face ≤ (C.packet.packet.box k).upper C.face := by constructor <;> omega
  have hnormal := C.literal k
  have full (i : Fin 4) : (g0 : ℤ) ≤ (C.packet.packet.box k).upper i - (C.packet.packet.box k).lower i := by
    by_cases hi : i = run
    · subst i
      rw [hnormal.1, hnormal.2]
      exact hlong
    · exact hmin'.trans (C.transverse_width k i hi).1
  have subwidth (i : Fin 4) :
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤
          (C.packet.packet.box k).upper i - (C.packet.packet.box k).lower i := by
    change min _ _ - max _ _ ≤ _
    have h₁ := min_le_left ((C.packet.packet.box k).upper i) ((F.boxAt x owner).upper i)
    have h₂ := le_max_left ((C.packet.packet.box k).lower i) ((F.boxAt x owner).lower i)
    omega
  have bound : ∀ i ≠ run, (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤ 2 * (extent : ℤ) :=
    fun i hi => (subwidth i).trans (C.transverse_width k i hi).2
  have hrunface : run ≠ C.face := C.face_ne.symm
  rcases C.fits k with hf | hf
  · rcases hf.intersecting_actual_owner hD hE owner hne with ho | ho
    · refine ⟨?_, bound, ?_⟩
      · intro i
        rw [ho, hf.negative_fragment_width hcross i]
        split_ifs with hi
        · exact hmin'.trans hdepth.1
        · exact full i
      · rw [ho, hf.negative_fragment_width hcross run, if_neg hrunface, hnormal.1, hnormal.2]
    · refine ⟨?_, bound, ?_⟩
      · intro i
        rw [ho, hf.positive_fragment_width hcross i]
        split_ifs with hi
        · exact hmin'.trans hdepth.2
        · exact full i
      · rw [ho, hf.positive_fragment_width hcross run, if_neg hrunface, hnormal.1, hnormal.2]
  · rcases hf.intersecting_actual_owner hE hD owner hne with ho | ho
    · refine ⟨?_, bound, ?_⟩
      · intro i
        rw [ho, hf.negative_fragment_width hcross i]
        split_ifs with hi
        · exact hmin'.trans hdepth.1
        · exact full i
      · rw [ho, hf.negative_fragment_width hcross run, if_neg hrunface, hnormal.1, hnormal.2]
    · refine ⟨?_, bound, ?_⟩
      · intro i
        rw [ho, hf.positive_fragment_width hcross i]
        split_ifs with hi
        · exact hmin'.trans hdepth.2
        · exact full i
      · rw [ho, hf.positive_fragment_width hcross run, if_neg hrunface, hnormal.1, hnormal.2]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.BoundedActualRunPacketChoice.owner_fragment_widths_p2mProof_423630a8ad93 := @ContinuousRectangleTilings.BoundedActualRunPacketChoice.owner_fragment_widths_p2mProof_423630a8ad93
