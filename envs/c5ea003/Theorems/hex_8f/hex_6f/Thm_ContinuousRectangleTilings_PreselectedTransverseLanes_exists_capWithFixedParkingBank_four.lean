-- Prove2me | Theorems.hex_8f.hex_6f.Thm_ContinuousRectangleTilings_PreselectedTransverseLanes_exists_capWithFixedParkingBank_four
-- name    : ContinuousRectangleTilings.PreselectedTransverseLanes.exists_capWithFixedParkingBank_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:18:53.248477+00:00
-- url     : https://prove2.me/theorems/8f6f8558-0378-555e-91e9-2ccd86215bc9
-- title:
--   Extending the cap roster with a fixed parking bank
-- statement:
--   Add the already chosen parking-bank compartments to the cap lookahead family. The original physical holes, outer collars and source counts remain the same. The added entries have the exact bank boxes as outer regions, with empty holes and no outlets.
-- source:
--   Lean project Theorems/RectangleTilingsCapWithFixedParkingBank.lean, lines 15–91. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Every dormant parking address is filled positively in the cap.
Such envelopes emit no sources, leaving the exact original omission. -/

set_option autoImplicit false
set_option maxHeartbeats 5900000
noncomputable section

section
namespace ContinuousRectangleTilings.PreselectedTransverseLanes
end ContinuousRectangleTilings.PreselectedTransverseLanes
open ContinuousRectangleTilings
open ContinuousRectangleTilings.PreselectedTransverseLanes

open scoped Classical

theorem ContinuousRectangleTilings.PreselectedTransverseLanes.exists_capWithFixedParkingBank_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ {ι τ κ : Type} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie A I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
      {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase A keys J O side gap margin),
    let bank := keys.product (Finset.univ : Finset (Fin 3))
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space →
    large ≤ side → 2 * space ≤ (side : ℤ) →
    (∀ j, (large : ℤ) ≤ A.upper j - A.lower j ∧ 2 * space ≤ A.upper j - A.lower j) →
    (M : ℕ) ∣ side → 0 < margin → 4 * coarse ≤ margin → 6 * coarse + 1 ≤ gap →
    (∀ p ∈ I, ∀ q ∈ bank, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    ∃ emptyHole : τ × Fin 3 → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie A (I.disjSum bank) (Sum.elim F emptyHole) start height pad coarse radius space,
      (I.disjSum bank).biUnion (fun p => ((Sum.elim F emptyHole) p).finsetCells) =
        I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ q, Y.outer (.inr q) = L.box q) ∧
      (∀ q (hq : q ∈ bank), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
      (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
      (∀ q ∈ bank, (emptyHole q).finsetCells = ∅) := by sorry
