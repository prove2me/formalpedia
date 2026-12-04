-- Prove2me | Theorems.hex_84.hex_62.Thm_ContinuousRectangleTilings_TwoAxisCondition_commonTransport_phaseStrip_positive
-- name    : ContinuousRectangleTilings.TwoAxisCondition.commonTransport_phaseStrip_positive
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:26:39.587979+00:00
-- url     : https://prove2.me/theorems/84626fcc-0d7a-541c-befa-fb5880d08221
-- title:
--   Positive phase strip on actual transport channels
-- statement:
--   If the local projected complements are positively tileable when neutral, fill a full transport phase strip outside the actual straight carriers and the chosen axis-and-residue class of target channels. Each period block uses only the carrier and port cross-sections that are active there.
-- source:
--   Lean project Theorems/RectangleTilingsPhaseResolvedTransport.lean, lines 12–101. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Resolve an entire literal phase class of a protected transport strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.commonTransport_phaseStrip_positive {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {κ ι : Type*} (i : Fin 4) (M n : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (start : ℤ) (F : Finset (Site 3))
    (I : Finset ι) (lower : ι → ℤ) (width : ι → ℕ) (base : ι → Finset (Site 3))
    (hLo : ∀ t ∈ I, lower t ≡ start [ZMOD (M : ℤ)])
    (hHi : ∀ t ∈ I, lower t + (width t : ℤ) ≡ start [ZMOD (M : ℤ)])
    (S : Finset κ) (normal : κ → Fin 4) (lo : κ → ℤ) (len : κ → ℕ) (foot : κ → Finset (Site 3))
    (hLen : ∀ t ∈ S, M ∣ len t)
    (hSep : (S : Set κ).PairwiseDisjoint (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t)))
    (hZero : finiteRegionCharge P (S.biUnion (fun t => extrudedRegion (normal t) (lo t) (len t) (foot t))) = 0) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    let z (k : ℕ) := start + ((k * M : ℕ) : ℤ)
    let active (k : ℕ) := I.filter fun t => lower t ≤ z k ∧ z k + (M : ℤ) ≤ lower t + (width t : ℤ)
    let phase := S.filter fun t => normal t = i ∧ lo t ≡ start [ZMOD (M : ℤ)]
    let ports (k : ℕ) := (phase.filter (fun t => lo t ≤ z k ∧ z k < lo t + (len t : ℤ))).biUnion foot
    let domain (k : ℕ) := F \ (active k).biUnion base
    let carrier := I.biUnion fun t => extrudedRegion i (lower t) (width t) (base t)
    let target := phase.biUnion fun t => extrudedRegion i (lo t) (len t) (foot t)
    (∀ k < n, ports k ⊆ domain k) → (∀ k < n, finiteRegionCharge Q (domain k) = 0) →
    (∀ k < n, finiteRegionCharge Q (domain k \ ports k) = 0 →
      FiniteRegionTiling Q (domain k \ ports k)) →
    FiniteRegionTiling P (extrudedRegion i start (n * M) F \ (carrier ∪ target)) := by sorry
