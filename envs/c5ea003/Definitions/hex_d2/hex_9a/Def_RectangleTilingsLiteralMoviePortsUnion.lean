-- Prove2me | Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
-- name    : RectangleTilingsLiteralMoviePortsUnion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:20.043062+00:00
-- url     : https://prove2.me/theorems/d29afd9a-ab54-584d-a877-58ceb5d66c9c
-- title:
--   RectangleTilingsLiteralMoviePortsUnion

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble all local stream boxes on one actual movie face. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}

def biUnion {κ : Type*} [Fintype κ] (U : κ → Finset (Site 4))
    (S : ∀ q, LiteralMoviePorts M movie face upper bound forward (U q))
    (hSep : Pairwise fun p q => Disjoint (U p) (U q)) :
    LiteralMoviePorts M movie face upper (Fintype.card κ * bound) forward (Finset.univ.biUnion U) := by
  classical
  let ι := Σ q : κ, Fin (S q).count
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hCard : Fintype.card ι ≤ Fintype.card κ * bound := by
    change Fintype.card (Σ q : κ, Fin (S q).count) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (fun q _ => (S q).count_le)).trans_eq (by simp)
  let box (j : Fin (Fintype.card ι)) := (S (e j).1).box (e j).2
  let normal (j : Fin (Fintype.card ι)) := (S (e j).1).normal (e j).2
  refine ⟨Fintype.card ι, hCard, box, normal,
    (fun j => (S (e j).1).normal_ne (e j).2),
    (fun j => (S (e j).1).normal_pos (e j).2),
    (fun j => (S (e j).1).periodic (e j).2),
    (fun j => (S (e j).1).transverse (e j).2),
    (fun j => (S (e j).1).on_face (e j).2), ?_, ?_⟩
  · have hSub (q : κ) (j : Fin (S q).count) : ((S q).box j).finsetCells ⊆ U q := by
      intro u hu
      rw [← (S q).cover]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    have hs : Pairwise fun p q : ι => Disjoint ((S p.1).box p.2).finsetCells ((S q.1).box q.2).finsetCells := by
      rintro ⟨p, j⟩ ⟨q, k⟩ hne
      by_cases h : p = q
      · subst q
        exact (S p).disjoint (fun he => hne (by cases he; rfl))
      · exact (hSep h).mono (hSub p j) (hSub q k)
    exact fun j k hn => hs (fun he => hn (e.injective he))
  · ext u
    constructor
    · intro hu
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      refine Finset.mem_biUnion.mpr ⟨(e j).1, Finset.mem_univ _, ?_⟩
      rw [← (S (e j).1).cover]
      exact Finset.mem_biUnion.mpr ⟨(e j).2, Finset.mem_univ _, hj⟩
    · intro hu
      obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
      rw [← (S q).cover] at hq
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
      refine Finset.mem_biUnion.mpr ⟨e.symm ⟨q, j⟩, Finset.mem_univ _, ?_⟩
      have eMem := congrArg (fun y : ι => u ∈ ((S y.1).box y.2).finsetCells)
        (e.apply_symm_apply ⟨q, j⟩)
      exact eMem.mpr hj

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts


