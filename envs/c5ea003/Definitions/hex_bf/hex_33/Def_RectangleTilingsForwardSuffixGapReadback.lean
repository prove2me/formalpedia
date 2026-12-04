-- Prove2me | Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
-- name    : RectangleTilingsForwardSuffixGapReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:12:33.399264+00:00
-- url     : https://prove2.me/theorems/bf33a649-ceff-52e8-ae4e-d205447bc154
-- title:
--   RectangleTilingsForwardSuffixGapReadback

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
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The stationary mask of a gap in the actual forward suffix is
exactly the last lattice slice of its preceding event block, for the
same complete physical and original-key bridge world.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

def maskedMovieSlice (movie : Fin 4) (z : ℤ) (world : Finset (Site 4)) (base : Finset (Site 3)) : Finset (Site 3) :=
  projectedRegionSlice movie z world ∩ base

theorem projectedRegionSlice_clippedSlab (movie : Fin 4) (z lo : ℤ) (height : ℕ)
    (world : Finset (Site 4)) (base : Finset (Site 3))
    (hz : lo ≤ z ∧ z < lo + (height : ℤ)) :
    projectedRegionSlice movie z (world ∩ extrudedRegion movie lo height base) =
      maskedMovieSlice movie z world base := by
  ext x
  have ht := mem_projectedRegionSlice_extrudedRegion movie lo z height base x
  rw [mem_projectedRegionSlice] at ht
  simp only [maskedMovieSlice, mem_projectedRegionSlice, Finset.mem_inter]
  rw [ht]
  tauto

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)





end ScheduledMovieRealization

end ContinuousRectangleTilings


