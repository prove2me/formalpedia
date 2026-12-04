-- Prove2me | Theorems.hex_a1.hex_cc.Thm_ContinuousRectangleTilings_exists_protectedTwoSidedCombFamily
-- name    : ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:07:49.416209+00:00
-- url     : https://prove2.me/theorems/a1cc6c40-7e6e-5bc6-b073-50a83a381076
-- title:
--   Protected two-sided combs for distinct terminal groups
-- statement:
--   Let finitely many groups have disjoint terminal sets in a three-dimensional grid, with injective first-coordinate labels. Suppose the allowed deck levels and common spine interval have the stated capacities, and obstacles obey the riser, elbow and spine blocker conditions. The groups have literal two-sided combs retaining their exact terminals, fitting the stretched grid, and having pairwise disjoint arenas that avoid all obstacles.
-- source:
--   Lean project Theorems/RectangleTilingsTwoSidedCombFamily.lean, lines 162–250.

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
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Simultaneous two-sided cohort combs with finite shelf exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton



namespace ContinuousRectangleTilings.TwoSidedCohortComb

open PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)







end ContinuousRectangleTilings.TwoSidedCohortComb

theorem ContinuousRectangleTilings.exists_protectedTwoSidedCombFamily {κ ι ρ : Type} [Fintype κ]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (deckBan spineBan : Finset ℤ) (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + (deckBan.card : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + (spineBan.card : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hTerminalDeck : ∀ c t, t ∈ members c → site t 2 ∈ deckBan)
    (hTerminalSpine : ∀ c t, t ∈ members c → site t 1 ∈ spineBan)
    (hRiser : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1)
    (hElbow : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan)
    (hSpine : ∀ o ∈ obstacles,
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ spineBan ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan) :
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∈ Finset.Ico deckLo deckHi ∧ (W c).level ∉ deckBan ∧
        (W c).spineY ∈ Finset.Ico spineLo spineHi ∧ (W c).spineY ∉ spineBan) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by sorry
