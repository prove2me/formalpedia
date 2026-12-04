-- Prove2me | Definitions.hex_de.hex_cd.Def_RectangleTilingsParallelArrayMovieParts
-- name    : RectangleTilingsParallelArrayMovieParts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:40:49.307774+00:00
-- url     : https://prove2.me/theorems/decd552e-4b5c-5da0-bcbb-a97d0b78fe5f
-- title:
--   RectangleTilingsParallelArrayMovieParts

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
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two emitting ends of the array machine can enclose a longer
periodic middle, whose array updates occupy only their original tracks. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

structure ParallelArrayMovieParts (M : ℕ+) (base : Finset (Site 3))
    (input output : ArrayBoundary P movie scale) (forward backward : Finset (Site 4))
    (start : ℤ) (H middleHeight : ℕ) where
  afterBirth : ArrayBoundary P movie scale
  middleInput : ArrayBoundary P movie scale
  updated : Finset (ArrayCarrier P)
  beforeDeath : ArrayBoundary P movie scale
  afterDeath : ArrayBoundary P movie scale
  birthStage : PositiveArrayStage base input afterBirth forward start H
  deathStage : PositiveArrayStage base beforeDeath afterDeath backward
    (start + ((H + middleHeight : ℕ) : ℤ)) H
  birthJoin : afterBirth.PhaseMatched M middleInput
  deathJoin :
    (middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) updated)).PhaseMatched M beforeDeath
  ordinaryMiddle : PositiveArrayStage base middleInput
    (middleInput.upwardBy (ArrayBoundary.incrementSelected (movie := movie) updated)) ∅
    (start + (H : ℤ)) middleHeight
  output_eq : afterDeath.shiftHeight (H + middleHeight) = output

namespace ParallelArrayMovieParts

variable {M : ℕ+} {base : Finset (Site 3)}
  {A B : ArrayBoundary P movie scale} {F G : Finset (Site 4)}
  {start : ℤ} {H middleHeight : ℕ}





end ParallelArrayMovieParts



end ContinuousRectangleTilings.ProjectedArray


