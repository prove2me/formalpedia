-- Prove2me | Theorems.hex_2a.hex_e5.Thm_ContinuousRectangleTilings_LiteralCohortStageCertificate_assemble_arrayStage_with_readback
-- name    : ContinuousRectangleTilings.LiteralCohortStageCertificate.assemble_arrayStage_with_readback
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:11:10.819478+00:00
-- url     : https://prove2.me/theorems/2ae567af-4e92-56bc-87dd-b024a0dfb47f
-- title:
--   Assembling literal cohort cuts on one positive array band
-- statement:
--   Given genuine certificates for disjoint cohort arenas, a tiled projected exterior and a positively tiled carrier prefill with the stated exact union identity, the theorem assembles one positive four-dimensional array stage. It leaves the physical cells and literal outlets reserved and retains exactly the given atoms at their own heights.
-- source:
--   Lean project Theorems/RectangleTilingsLiteralCohortArrayStage.lean, lines 42–222. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Close a physical event band around its actual array inventory and top ports. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray

theorem ContinuousRectangleTilings.LiteralCohortStageCertificate.assemble_arrayStage_with_readback {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {scale upper bound height : ℕ} {start : ℤ} {κ : Type} [Fintype κ]
    (cut : κ → ℤ) (arena input : κ → Finset (Site 3)) (count : κ → ℕ)
    (a : ∀ c, Fin (count c) → Atom P)
    (C : ∀ c, LiteralCohortStageCertificate P M movie scale upper bound start (cut c) height (arena c) (input c) (a c))
    (base parked : Finset (Site 3)) (physical prefill : Finset (Site 4))
    (hScale : 0 < scale) (hPark : parked ⊆ base)
    (hIn : ∀ c, arena c ⊆ base \ parked) (hPair : Pairwise fun c d => Disjoint (arena c) (arena d))
    (hRepeat : ∀ R ∈ P, (R movie : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P movie) ((base \ parked) \ Finset.univ.biUnion arena))
    (hLedger : physical ∪ prefill = extrudedRegion movie start height parked ∪
      Finset.univ.biUnion (fun c => literalPrefixRegion movie start (cut c) (input c)))
    (hPrefillClear : Disjoint prefill physical) (hPrefill : FiniteRegionTiling P prefill) :
    let ports := Finset.univ.biUnion fun c => (C c).ports
    ∃ A : ArrayBoundary P movie scale,
      Nonempty (LiteralMoviePorts M movie (start + (height : ℤ)) upper (Fintype.card κ * bound) true ports) ∧
      (∀ c j, ((a c j).tile, (a c j).anchor) ∈ A.carriers ∧
        A.atom ((a c j).tile, (a c j).anchor) = a c j) ∧
      (∀ p ∈ A.carriers, ∃ c j, A.atom p = a c j) ∧
      PositiveArrayStage base (ArrayBoundary.empty P movie scale) A (physical ∪ ports) start height := by sorry
