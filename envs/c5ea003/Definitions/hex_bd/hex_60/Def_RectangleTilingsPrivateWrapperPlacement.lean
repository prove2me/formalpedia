-- Prove2me | Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
-- name    : RectangleTilingsPrivateWrapperPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:45:33.462236+00:00
-- url     : https://prove2.me/theorems/bd600df6-dadd-50a3-9b19-15336aff0926
-- title:
--   RectangleTilingsPrivateWrapperPlacement

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Actual quantitative placement of the central marked wrapper

Columns are selected against the complete rod inventory. The common
movie interval is selected against native rooms and non-target rods;
only endpoints of long target-normal rods enter that search. The true
short-coordinate exclusions then certify every common stem and spine.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours PrivateColumnPlacement RodTerminalEscapes

def leftEdge (B : HalfOpenLatticeBox 2) (margin : ℕ) : ℤ := B.lower 0 + margin
def rightEdge (B : HalfOpenLatticeBox 2) (margin : ℕ) : ℤ := B.upper 0 - margin

structure SelectedPlacement {κ ι : Type} [Fintype κ]
    (J : Finset ι) (T : κ → HalfOpenLatticeBox 2) (R : ι → HalfOpenLatticeBox 3)
    (normal : ι → Fin 3) (own : κ → ι) (start : κ → ℤ) (height : κ → ℕ)
    (B : HalfOpenLatticeBox 2) (lower upper phase : ℤ)
    (N K M width a gap margin length : ℕ)
    (q : κ → Site 2) (y : κ → ℤ) (level spineY : ℤ) : Prop where
  native : MarkedEscapeSpec Finset.univ J T R normal own start height B N K M width a gap margin q y
  commonLower : lower + (margin : ℤ) ≤ level
  commonUpper : level + (length : ℤ) + margin ≤ upper
  commonPhase : Int.ModEq (M : ℤ) level phase
  commonEndPhase : Int.ModEq (M : ℤ) (level + length) phase
  commonNative : ∀ i, level + (length : ℤ) + gap ≤ start i ∨ start i + height i + (gap : ℤ) ≤ level
  commonForeign : ∀ r ∈ J, normal r ≠ 0 → level + (length : ℤ) + gap ≤ (R r).lower 0 ∨
    (R r).upper 0 + (gap : ℤ) ≤ level
  commonEndpoints : ∀ r ∈ J, ∀ endpoint : Bool,
    level + (length : ℤ) + gap ≤ (if endpoint then (R r).upper 0 else (R r).lower 0) ∨
      (if endpoint then (R r).upper 0 else (R r).lower 0) + (gap : ℤ) ≤ level
  spineLower : B.lower 1 + (margin : ℤ) ≤ spineY
  spineUpper : spineY + (a : ℤ) + margin ≤ B.upper 1
  spineNear : |spineY - (B.lower 1 + (margin : ℤ))| ≤ PrivateSpinePlacement.searchRadius N K M width a gap
  spinePhase : Int.ModEq (M : ℤ) spineY (B.lower 1 + (margin : ℤ))
  spineColumns : ∀ i, q i 1 + (a : ℤ) + gap ≤ spineY ∨ spineY + (a : ℤ) + gap ≤ q i 1
  stemsProtected : ∀ i r, r ∈ J →
    (tailPrismBox level length (PrivateColumnComb.stem a (q i) spineY)).SeparatedBy (R r) gap
  spineProtected : ∀ r ∈ J,
    (tailPrismBox level length (PrivateColumnComb.spine a (leftEdge B margin) (rightEdge B margin) spineY)).SeparatedBy (R r) gap
  periodPositive : 0 < M
  nativeCount : Fintype.card κ ≤ N
  sourceInside : ∀ i, (T i).IsNestedIn B
  sourceFat : ∀ i j, (a : ℤ) ≤ (T i).upper j - (T i).lower j
  sourceWidth : ∀ i j, (T i).upper j - (T i).lower j ≤ (width : ℤ)
  sourceSeparation : Pairwise fun i k => (tailPrismBox (start i) (height i) (T i)).SeparatedBy
    (tailPrismBox (start k) (height k) (T k)) (2 * radius N K M width a gap margin + gap)
  columnRoom : ∀ j, 2 * (lookupWidth N (N + K) M width a gap : ℤ) + a + 2 * margin ≤ B.upper j - B.lower j







end ContinuousRectangleTilings.PrivateWrapper


