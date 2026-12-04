-- Prove2me | Definitions.hex_85.hex_a1.Def_RectangleTilingsActualInwardOrdinaryCellShape
-- name    : RectangleTilingsActualInwardOrdinaryCellShape
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:13:05.931553+00:00
-- url     : https://prove2.me/theorems/85a13aad-3a9c-51bf-bd54-92914482e009
-- title:
--   RectangleTilingsActualInwardOrdinaryCellShape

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_d0.hex_b8.Def_RectangleTilingsOrdinaryBankPhysicalAvoidance
import Definitions.hex_4f.hex_9d.Def_RectangleTilingsOrdinaryRegistryBankClearance
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read all time and physical slice facts for an actual ordinary cell from
the schedule and the real wrapped boxes. Earlier cap lanes are stationary. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

structure InwardOrdinaryCellShape {M : ℕ+} {movie : Fin 4} {lo hi : ℤ}
    (C : LiteralMovieChronology lo hi M) (k : Fin C.count) (base : Finset (Site 3))
    (birth park : EventInterval) (physical : Finset (Site 4)) (native released : Finset (Site 3)) where
  birth_start : birth.lower = (C.cell k.val).lower
  birth_end : birth.upper = park.lower
  park_end : park.upper = (C.cell k.val).upper
  birth_large : (M : ℕ) ≤ birth.width
  birth_period : (M : ℕ) ∣ birth.width
  park_pos : 0 < park.width
  park_period : (M : ℕ) ∣ park.width
  park_before_finish : park.upper ≤ hi
  park_finish_phase : park.upper ≡ hi [ZMOD (M : ℤ)]
  emission : maskedMovieSlice movie (park.lower - 1) physical base = native ∪ released
  stationary : physical ∩ extrudedRegion movie park.lower park.width base =
    extrudedRegion movie park.lower park.width native

end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)



end ContinuousRectangleTilings.ScheduledMovieRealization


