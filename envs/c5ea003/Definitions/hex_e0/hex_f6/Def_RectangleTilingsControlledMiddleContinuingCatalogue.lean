-- Prove2me | Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
-- name    : RectangleTilingsControlledMiddleContinuingCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:50.06683+00:00
-- url     : https://prove2.me/theorems/e0f66f46-8021-558b-bc7e-4bf093f9041f
-- title:
--   RectangleTilingsControlledMiddleContinuingCatalogue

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual continuing enclosures selected before the counted native spine.
Early normal wall gaps are independent of the late mesh. Near walls and
phase cuts are absorbed into the enclosure; the original raw union remains
literal. The full phase-cap and registry metadata are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure ControlledMiddleContinuingCatalogue {ι κ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
    (own : ι → Fin 3) (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3)
    (r : CollectorPhaseGroup M) {pad : ℕ} (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C fine registeredGap loss bound earlyGap : ℕ) where
  data : MiddleContinuingCatalogue P M movie A I raw J registered r window time height C fine registeredGap
  cap : ∀ p ∈ I,
    (((data.E p).upper r.1 ≤ A.lower r.1 ∨ window.start ≤ (data.E p).lower r.1) ∨
      (data.E p).lower r.1 ≤ A.lower r.1 ∧ window.start ≤ (data.E p).upper r.1) ∧
    (((data.E p).upper r.1 ≤ window.finish ∨ A.upper r.1 ≤ (data.E p).lower r.1) ∨
      (data.E p).lower r.1 ≤ window.finish ∧ A.upper r.1 ≤ (data.E p).upper r.1)
  growth : ∀ p ∈ I, ∀ j,
    (raw p).lower j - (data.E p).lower j < (loss : ℤ) ∧
      (data.E p).upper j - (raw p).upper j < (loss : ℤ)
  short_width : ∀ p ∈ I, ∀ j ≠ own p,
    (data.E p).upper j - (data.E p).lower j ≤ ((bound + loss + loss : ℕ) : ℤ)
  short_walls : ∀ p ∈ I, ∀ j ≠ own p,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (data.E p).lower j ∧
      (data.E p).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j



end ContinuousRectangleTilings


