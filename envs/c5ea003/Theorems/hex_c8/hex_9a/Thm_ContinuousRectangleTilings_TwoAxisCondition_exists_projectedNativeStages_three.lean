-- Prove2me | Theorems.hex_c8.hex_9a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_projectedNativeStages_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_projectedNativeStages_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:09:08.33196+00:00
-- url     : https://prove2.me/theorems/c89ac155-0546-55af-9482-c4edd6d59125
-- title:
--   Realized projected native stage in three dimensions
-- statement:
--   Build a projected native stage from separated physical boxes and the foreign stock of a phase. The stage contains the actual native room and receiver data, with the stated width, guard, phase and locality thresholds and a positive enclosure filling for each receiver.
-- source:
--   Lean project Theorems/RectangleTilingsProjectedNativeStage.lean, lines 51–168. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a7.hex_ef.Def_RectangleTilingsProjectedNativeStage
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_fc.hex_1c.Def_RectangleTilingsProjectedSpineScales
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the selected native enclosures and their literal packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_projectedNativeStages_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ physicalBound : ℕ, ∃ nativeK nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
    ∀ (fine : ℕ+) (capK capFat gap rodBound capDepth N K rim collarHeight : ℕ),
      nativeClear ≤ gap → a * (M : ℕ) + gap ≤ collarHeight → (M : ℕ) ∣ collarHeight →
      2 * (fine : ℕ) ≤ rim →
    let scale := projectedSpineEarlyScales M fine a nativeK capK nativeFat capFat gap physicalBound rodBound capDepth N K
    let side := 2 * (a * (M : ℕ) + gap) + 2 * gap + nativeK * (a * (M : ℕ) + (M : ℕ) + gap)
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (raw : κ → HalfOpenLatticeBox 3) (J : Finset ι)
      (foreign : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
      (lo hi phase : ℤ) (grid : Site 3),
    Fintype.card κ ≤ N → J.card ≤ K →
    (∀ j, width ≤ A.upper j - A.lower j) →
    (∀ i, (raw i).IsNestedIn A) →
    (∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
      (raw i).upper j - (raw i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
      ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j)) →
    (∀ r ∈ J, ∀ j, j ≠ normal r → (foreign r).upper j - (foreign r).lower j ≤ (rodBound : ℤ)) →
    (∀ i r, r ∈ J → r ≠ own i → (raw i).SeparatedBy (foreign r) guard) →
    (Pairwise fun i j => (raw i).SeparatedBy (raw j) guard) →
    A.lower 0 ≤ lo → hi ≤ A.upper 0 → lo ≡ phase [ZMOD (M : ℤ)] → hi ≡ phase [ZMOD (M : ℤ)] →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) → height ≤ hi - lo →
    (∀ j, B.lower j - A.lower j.succ ≤ ((2 * (fine : ℕ) : ℕ) : ℤ) ∧
      A.upper j.succ - B.upper j ≤ ((2 * (fine : ℕ) : ℕ) : ℤ)) →
    Nonempty (ProjectedNativeStage P M fine a nativeK gap collarHeight side rim A B raw lo hi phase grid scale.nativeReach) := by sorry
