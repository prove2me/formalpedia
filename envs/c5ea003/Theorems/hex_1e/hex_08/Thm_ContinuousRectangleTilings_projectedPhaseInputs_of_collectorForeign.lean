-- Prove2me | Theorems.hex_1e.hex_08.Thm_ContinuousRectangleTilings_projectedPhaseInputs_of_collectorForeign
-- name    : ContinuousRectangleTilings.projectedPhaseInputs_of_collectorForeign
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:15:20.834937+00:00
-- url     : https://prove2.me/theorems/1e083b92-baf2-5291-be42-9112464754ca
-- title:
--   Collector foreign data supplies the projected phase inputs
-- statement:
--   A collector registry with separated raw sources, foreign boxes and terminal footprints satisfying the grid and boundary shape bounds yields the projected phase input record after reindexing the phase direction to the first coordinate.
-- source:
--   Lean project Theorems/RectangleTilingsCollectorPhaseForeignRegistry.lean, lines 47–150. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_e8.hex_8c.Def_RectangleTilingsCollectorPhaseForeignRegistry
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Register the original reserved continuing boxes and all original terminal keys
in a collector phase in its normal-first projected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.projectedPhaseInputs_of_collectorForeign {κ ι τ : Type} [Fintype κ]
    (A : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (I : Finset ι) (E : ι → HalfOpenLatticeBox 3) (T : Finset τ)
    (ends : τ → HalfOpenLatticeBox 3) (endNormal : τ → Fin 3)
    (axis : Fin 3) (e : Fin 3 ≃ Fin 3) (he : e 0 = axis)
    (own helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3)
    (M fine minimum oldBound rodBound earlyGap : ℕ) (guard width height : ℤ)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (hLo : A.lower axis ≤ lo) (hHi : hi ≤ A.upper axis) (hPhase : hi ≡ lo [ZMOD (M : ℤ)])
    (hHeight : height ≤ hi - lo) (hWidth : ∀ j ≠ axis, width ≤ A.upper j - A.lower j)
    (hNest : ∀ i, (raw i).IsNestedIn A)
    (hRawWidth : ∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (oldBound : ℤ))
    (hRawWalls : ∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j))
    (hRawPair : Pairwise fun i j => (raw i).SeparatedBy (raw j) guard)
    (hOldE : ∀ i q, q ∈ I → (raw i).SeparatedBy (E q) guard)
    (hOldEnd : ∀ i b, b ∈ T → (raw i).SeparatedBy (ends b) guard)
    (hE : ∀ q ∈ I, (E q).IsNestedIn A) (hEnd : ∀ b ∈ T, (ends b).IsNestedIn A)
    (hEWidth : ∀ q ∈ I, ∀ j ≠ own q, (E q).upper j - (E q).lower j ≤ (rodBound : ℤ))
    (hEndWidth : ∀ b ∈ T, ∀ j, j ≠ endNormal b → (ends b).upper j - (ends b).lower j ≤ (rodBound : ℤ))
    (hEWalls : ∀ q ∈ I, ∀ j ≠ own q, A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (E q).lower j ∧
      (E q).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hEndWalls : ∀ b ∈ T, ∀ j, j ≠ endNormal b → A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (ends b).lower j ∧
      (ends b).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hPeriod : ∀ q ∈ I, helper q ≠ axis ∧ (M : ℤ) ∣ (E q).upper (helper q) - (E q).lower (helper q))
    (hPair : (I : Set ι).Pairwise fun i j => (E i).SeparatedBy (E j) 1)
    (hGrid : ∀ q ∈ I, ∀ j ≠ axis,
      (E q).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine ∧
      (E q).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (grid j) fine)
    (hShape : ∀ q ∈ I,
      (((E q).upper axis ≤ A.lower axis ∨ lo ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ A.lower axis ∧ lo ≤ (E q).upper axis) ∧
      (((E q).upper axis ≤ hi ∨ A.upper axis ≤ (E q).lower axis) ∨
        (E q).lower axis ≤ hi ∧ A.upper axis ≤ (E q).upper axis)) :
    ProjectedPhaseInputs (A.reindex e) (fun i => (raw i).reindex e) (I.disjSum T) (I.disjSum ∅)
      (collectorPhaseForeign e E ends) (collectorPhaseForeignNormal e own endNormal)
      (Sum.elim (fun q => e.symm (helper q)) (fun _ => 0))
      lo hi (fun j => grid (e j)) M fine minimum oldBound rodBound earlyGap guard width height := by sorry
