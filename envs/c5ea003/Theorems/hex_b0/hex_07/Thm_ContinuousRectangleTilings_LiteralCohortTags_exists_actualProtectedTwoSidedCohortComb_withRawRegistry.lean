-- Prove2me | Theorems.hex_b0.hex_07.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_actualProtectedTwoSidedCohortComb_withRawRegistry
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_actualProtectedTwoSidedCohortComb_withRawRegistry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:31:08.409478+00:00
-- url     : https://prove2.me/theorems/b007f6b7-d91b-5606-8816-b89344856ecc
-- title:
--   Protected two-sided cohort routes with the actual raw registry
-- statement:
--   Given prepared lead sites, finite stationary and raw box registries, and compatible room compartments, the theorem chooses the common grid and a separate two-sided comb for each cohort. It places the array rooms within their compartments. The resulting route regions are mutually disjoint and avoid both the registered obstacles and every literal native lead.
-- source:
--   Lean project Theorems/RectangleTilingsActualTwoSidedCombRegistry.lean, lines 13–133. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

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
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Register room clearance independently of the endpoints of actual leads. -/
set_option autoImplicit false
set_option maxHeartbeats 7100000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_actualProtectedTwoSidedCohortComb_withRawRegistry {ι V ρ : Type} [Fintype V]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (mesh fat margin rawWidth stationaryWidth : ℕ)
    (hMesh : 0 < mesh)
    (raw registeredRaw : V → HalfOpenLatticeBox 3) (owner : Slot S level len start top → V)
    (old q : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3)
    (O : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hRaw : ∀ v j, (raw v).upper j - (raw v).lower j ≤ (rawWidth : ℤ))
    (hRegistered : ∀ v j, (registeredRaw v).upper j - (registeredRaw v).lower j ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ O, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ))
    (hSame : ∀ i j, j ≠ (2 : Fin 3) → q i j = old i j)
    (hInj : Function.Injective fun i => q i 1)
    (hBan : ∀ i, old i 1 ∉ stationaryLeadBans O obstacle long mesh 1)
    (hRay : ∀ i, q i 2 ∉ blockedCohortMeshLabels Finset.univ registeredRaw mesh 2 ∧
      q i 2 ∉ blockedCohortMeshLabels (O.filter fun r => long r = 1) obstacle mesh 2)
    (hTang : ∀ i, (raw (owner i)).lower 0 ≤ (placedGridRoom mesh (q i)).lower 0 ∧
      (placedGridRoom mesh (q i)).upper 0 ≤ (raw (owner i)).upper 0) :
    let e := cohortRoutingAxes
    let I := (Finset.univ : Finset V).disjSum O
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let width := max rawWidth stationaryWidth
    let deck := nCuts + I.card * width + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + I.card * width + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let compliant (R : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + (fat : ℤ) + gridPitch mesh ≤ R.lower j ∧
        R.upper j + (fat : ℤ) + gridPitch mesh ≤ B.upper j
    (∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ i, compliant (placedGridRoom mesh (q i))) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (margin : ℤ) + ((nCuts : ℤ) + (I.card * width + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, (B.reindex e).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch mesh ∧
        grid.upper j * gridPitch mesh + (fat : ℤ) ≤ (B.reindex e).upper j) ∧
      ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim q array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, TwoSidedCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
        (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite e (site (order z j).val)) ∧
        (∀ z j, (compartment z).lower j + (margin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
          (placedGridRoom mesh (array z)).upper j + (margin : ℤ) ≤ (compartment z).upper j) ∧
        (∀ z, ((W z).physical mesh hMesh).arena ⊆
          (stretchedLatticeBox (fun _ t => t * gridPitch mesh) grid).finsetCells) ∧
        (Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena) ∧
        (∀ z, Disjoint ((W z).physical mesh hMesh).arena (I.biUnion fun r =>
          ((Sum.elim registeredRaw obstacle r).reindex e).finsetCells)) ∧
        ∀ z t, Disjoint ((W z).physical mesh hMesh).arena
          ((nativeWideLeadTube (raw (owner t)) mesh (q t) (side t) false).reindex e).finsetCells := by sorry
