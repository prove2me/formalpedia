-- Prove2me | Theorems.hex_c9.hex_ca.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_exists_coarse_normal_cuts
-- name    : ContinuousRectangleTilings.RawWholeFingerGeometry.exists_coarse_normal_cuts
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:18:35.361729+00:00
-- url     : https://prove2.me/theorems/c9cad6d5-1316-559c-82db-fd64eda19529
-- title:
--   Coarse normal cuts for the physical native rooms
-- statement:
--   Given the raw native-room geometry and the stated room loss, wall clearance and period-phase hypotheses, each room admits coarse cuts enclosing its clamped normal interval. The cuts lie in the declared time range and phase, are at least one mesh apart, and each extends at most three mesh lengths beyond the appropriate clamped endpoint. A physical face off the ambient wall yields a cut strictly inside the corresponding end.
-- source:
--   Lean project Theorems/RectangleTilingsWholeFingerNormalCuts.lean, lines 12–97.

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Actual whole fingers admit late normal grid cuts without a late normal ambient congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.RawWholeFingerGeometry.exists_coarse_normal_cuts {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (hLower : ∀ i, (physical i).lower 0 = ambient.lower 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ (physical i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i, (physical i).upper 0 = ambient.upper 0 ∨
      ((2 * capDepth + 10 * (mesh : ℕ) : ℕ) : ℤ) ≤ ambient.upper 0 - (physical i).upper 0)
    (hPeriod : normalPeriod ∣ (mesh : ℕ))
    (hLoPhase : lo ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hHiPhase : hi ≡ phase [ZMOD (normalPeriod : ℤ)]) :
    ∃ lower upper : κ → ℕ, ∀ i,
      lower i ≤ (hi - lo).toNat / (mesh : ℕ) ∧ upper i ≤ (hi - lo).toNat / (mesh : ℕ) ∧
      let left := regularIntervalCut lo (hi - lo).toNat mesh (lower i)
      let right := regularIntervalCut lo (hi - lo).toNat mesh (upper i)
      lo ≤ left ∧ left ≤ max lo ((room i).lower 0) ∧ min hi ((room i).upper 0) ≤ right ∧ right ≤ hi ∧
      (mesh : ℤ) ≤ right - left ∧
      max lo ((room i).lower 0) - left ≤ 3 * (mesh : ℤ) ∧
      right - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ) ∧
      left ≡ phase [ZMOD (normalPeriod : ℤ)] ∧ right ≡ phase [ZMOD (normalPeriod : ℤ)] ∧
      ((physical i).lower 0 ≠ ambient.lower 0 → lo < left) ∧
      ((physical i).upper 0 ≠ ambient.upper 0 → right < hi) := by sorry
