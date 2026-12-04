-- Prove2me | Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
-- name    : RectangleTilingsPhaseWrapperRestore
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:20:56.610641+00:00
-- url     : https://prove2.me/theorems/ff74842b-333f-5471-af8a-f852cda27a54
-- title:
--   RectangleTilingsPhaseWrapperRestore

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore the full physical wrapper and the padding of waiting streams. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- A checked positive padding can be filled after recoding, while the
literal inner footprint and all other reserved regions stay in place. -/
theorem FiniteRegionTiling.restore_relative_region {d : ℕ} {P : Finset (Box d)}
    {whole keep outer inner : Finset (Site d)}
    (hOuter : outer ⊆ whole) (hIn : inner ⊆ outer) (hKeep : Disjoint keep outer)
    (hFill : FiniteRegionTiling P (whole \ (keep ∪ outer))) (hPatch : FiniteRegionTiling P (outer \ inner)) :
    FiniteRegionTiling P (whole \ (keep ∪ inner)) := by
  have hSep : Disjoint (whole \ (keep ∪ outer)) (outer \ inner) :=
    (Finset.sdiff_disjoint.mono_right Finset.subset_union_right).mono_right Finset.sdiff_subset
  have hEq : (whole \ (keep ∪ outer)) ∪ (outer \ inner) = whole \ (keep ∪ inner) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hw, hn⟩ | ⟨ho, hn⟩)
      · exact ⟨hw, fun h => hn (h.imp id (hIn ·))⟩
      · refine ⟨hOuter ho, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.mp hKeep h ho
        · exact hn h
    · rintro ⟨hw, hn⟩
      by_cases h : u ∈ outer
      · exact Or.inr ⟨h, fun h' => hn (Or.inr h')⟩
      · exact Or.inl ⟨hw, fun h' => h'.elim (fun hh => hn (Or.inl hh)) h⟩
  exact hEq ▸ hFill.union hPatch hSep



end ContinuousRectangleTilings


