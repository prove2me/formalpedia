-- Prove2me | Definitions.hex_b4.hex_c9.Def_RectangleTilingsActualCapEmitterCountWeakening
-- name    : RectangleTilingsActualCapEmitterCountWeakening
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:37:23.562048+00:00
-- url     : https://prove2.me/theorems/b4c95ff6-da64-54ff-9645-ff2152ed53d6
-- title:
--   RectangleTilingsActualCapEmitterCountWeakening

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
import Definitions.hex_b4.hex_03.Def_RectangleTilingsLiteralMoviePortAppend
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Include a second cap compiler's count in the early room budget
without moving the actual outlets of the existing compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ScheduledMovieRealization

def ScheduledMovieRealization.UpperCapMachineOutput.weakenBounds
    {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
    {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X R regularGuard lookWidth lookReach}
    {scale aperture arrayBound portBound arrayBound' portBound' : ℕ} {guard : ℤ}
    {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
    {rows cols width depth side margin arrayGap machineGap n : ℕ}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard O obstacles
      rows cols width depth side margin arrayGap machineGap n row col)
    (hArrays : arrayBound ≤ arrayBound') (hPorts : portBound ≤ portBound') :
    UpperCapMachineOutput Y scale aperture arrayBound' portBound' guard O obstacles
      rows cols width depth side margin arrayGap machineGap n row col where
  machine := Z.machine
  cell := Z.cell
  array := Z.array
  channels := Z.channels
  ports := Z.ports.weakenBounds le_rfl hPorts
  machine_size := Z.machine_size
  machine_avoid := Z.machine_avoid
  cell_nested := Z.cell_nested
  cell_size := Z.cell_size
  cell_strips := Z.cell_strips
  cell_pair := Z.cell_pair
  array_count := Z.array_count.trans hArrays
  array_heights := Z.array_heights
  array_slots := Z.array_slots
  port_width := Z.port_width
  port_pair := Z.port_pair
  active_clear := Z.active_clear
  no_outlet_clear := Z.no_outlet_clear
  neighbor_clear := Z.neighbor_clear
  normal_wall := Z.normal_wall
  stage := Z.stage
  transverse_guard := Z.transverse_guard
  normal_far := Z.normal_far





end ContinuousRectangleTilings


