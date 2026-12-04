-- Prove2me | Theorems.hex_fc.hex_3d.Thm_ContinuousRectangleTilings_exists_protectedNativeLeadSites_withRawRegistry
-- name    : ContinuousRectangleTilings.exists_protectedNativeLeadSites_withRawRegistry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:17:27.419084+00:00
-- url     : https://prove2.me/theorems/fc3d661c-707e-5b94-8995-bfa678c01cf0
-- title:
--   Protecting native lead sites against the actual raw registry
-- statement:
--   Given fixed transverse labels, an actual raw-box registry, stationary rod bounds and enough normal ray room, the theorem chooses native lead sites and whole lead tubes. Normal and designated transverse labels are injective, the tubes avoid the stationary obstacles, and the selected normal labels avoid the protected raw and stationary lists.
-- source:
--   Lean project Theorems/RectangleTilingsNativeLeadsWithRawRegistry.lean, lines 12–121. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Preserve the lead geometry while allowing clearance registers larger than each endpoint box. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_protectedNativeLeadSites_withRawRegistry {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw registeredRaw : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hNest : ∀ v, (raw v).IsNestedIn B)
    (hWidth : ∀ v, (registeredRaw v).upper 2 - (registeredRaw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S R long T j)
    (hOld : Function.Injective fun i => old i 1) :
    let rayBudget := minimum + ((Fintype.card V * rawWidth + S.card * stationaryWidth) + Fintype.card I + 1) *
      (4 * T) + 3 * T
    (∀ i, if side i then (rayBudget : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (rayBudget : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2) →
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) registeredRaw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) R T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn B ∧ (outer i).IsNestedIn B ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i, let G := nativeWideLeadGuard (raw (owner i)) (side i) rayBudget
        (placedGridRoom T (q i)).IsNestedIn G ∧ (outer i).IsNestedIn G) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (R r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by sorry
