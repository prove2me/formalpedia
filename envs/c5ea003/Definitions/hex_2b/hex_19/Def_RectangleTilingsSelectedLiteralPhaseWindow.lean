-- Prove2me | Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
-- name    : RectangleTilingsSelectedLiteralPhaseWindow
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:53:37.687844+00:00
-- url     : https://prove2.me/theorems/2b199334-1eac-5b4a-836d-77a4e2d2d5f9
-- title:
--   RectangleTilingsSelectedLiteralPhaseWindow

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
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_5f.hex_bd.Def_RectangleTilingsPhaseGroupedActiveSources
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip

/-! Select the literal normal window for a collector slot. A terminal that
retains its original endpoint margins lies in the central slab, including
when it meets an outer wall in its own normal direction. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure SelectedLiteralPhaseWindow {M : ℕ+} (A : HalfOpenLatticeBox 3)
    (r : CollectorPhaseGroup M) (pad : ℕ) where
  start : ℤ
  n : ℕ
  startInside : A.lower r.1 ≤ start
  finishInside : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper r.1
  nonzero : 0 < n
  startPhase : start ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
  finishPhase : start + ((n * (M : ℕ) : ℕ) : ℤ) ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)]
  lowerAtWall : if A.lower r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then start = A.lower r.1
    else (pad : ℤ) ≤ start - A.lower r.1
  upperAtWall : if A.upper r.1 ≡ (r.2.val : ℤ) [ZMOD (M : ℤ)] then
    start + ((n * (M : ℕ) : ℕ) : ℤ) = A.upper r.1
    else (pad : ℤ) ≤ A.upper r.1 - (start + ((n * (M : ℕ) : ℕ) : ℤ))
  lowerDepth : start - A.lower r.1 < ((pad + (M : ℕ) : ℕ) : ℤ)
  upperDepth : A.upper r.1 - (start + ((n * (M : ℕ) : ℕ) : ℤ)) < ((pad + (M : ℕ) : ℕ) : ℤ)
  retains : ∀ {movie : Fin 4} (time : ℤ) (height : ℕ) (X : PeriodicMovieClip M movie),
    X.phaseGroup = r → X.NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)) →
    start ≤ X.normalStart ∧ X.normalStart + (X.normalLength : ℤ) ≤ start + ((n * (M : ℕ) : ℕ) : ℤ)

namespace SelectedLiteralPhaseWindow

variable {M : ℕ+} {A : HalfOpenLatticeBox 3} {r : CollectorPhaseGroup M} {pad : ℕ}

/-- The end of the actual catalogue of period-long normal blocks. -/
def finish (W : SelectedLiteralPhaseWindow A r pad) : ℤ :=
  W.start + ((W.n * (M : ℕ) : ℕ) : ℤ)









end SelectedLiteralPhaseWindow
end ContinuousRectangleTilings


