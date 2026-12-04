-- Prove2me | Definitions.hex_22.hex_a5.Def_RectangleTilingsBoundaryRecoderChronology
-- name    : RectangleTilingsBoundaryRecoderChronology
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:53:32.931811+00:00
-- url     : https://prove2.me/theorems/22a50a18-7611-58ab-ae4a-a67d389cf4ce
-- title:
--   RectangleTilingsBoundaryRecoderChronology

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology

/-! A boundary-retaining recoder leaves two full periodic pads around
the complete list of internal normal/residue slots. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000

namespace ContinuousRectangleTilings

structure BoundaryRecoderChronology (M : ℕ+) (W : EventInterval)
    (pad terminalMax slotWidth : ℕ) where
  rear : ℕ
  rear_ge : pad ≤ rear
  pad_periodic : (M : ℕ) ∣ pad
  rear_periodic : (M : ℕ) ∣ rear
  slot_periodic : (M : ℕ) ∣ slotWidth
  room : pad + (3 * (M : ℕ)) * slotWidth + rear = W.width
  core : LiteralMovieChronology (W.lower + (pad : ℤ)) (W.upper - (rear : ℤ)) M
  count : core.count = 3 * (M : ℕ)
  slots : ∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
    (core.cell k).lower = W.lower + ((pad + k * slotWidth : ℕ) : ℤ) ∧
    (core.cell k).upper = W.upper - ((rear + ((3 * (M : ℕ)) - (k + 1)) * slotWidth : ℕ) : ℤ) ∧
    (core.cell k).width = slotWidth
  terminal_fits_pad : terminalMax ≤ pad
  terminal_fits_slot : terminalMax ≤ slotWidth



namespace BoundaryRecoderChronology

variable {M : ℕ+} {W : EventInterval} {pad terminalMax slotWidth : ℕ}
    (D : BoundaryRecoderChronology M W pad terminalMax slotWidth)





end BoundaryRecoderChronology
end ContinuousRectangleTilings


