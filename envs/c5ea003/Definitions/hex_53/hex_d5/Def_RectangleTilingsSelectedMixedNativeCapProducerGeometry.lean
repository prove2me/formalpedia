-- Prove2me | Definitions.hex_53.hex_d5.Def_RectangleTilingsSelectedMixedNativeCapProducerGeometry
-- name    : RectangleTilingsSelectedMixedNativeCapProducerGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:38:33.359481+00:00
-- url     : https://prove2.me/theorems/53d5241c-ea04-51e9-9043-44bba0a998b8
-- title:
--   RectangleTilingsSelectedMixedNativeCapProducerGeometry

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_4c.hex_eb.Def_RectangleTilingsMixedProducerRegistryBounds
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Construct the second collector on the actual mixed native/cap
registry. Every foreign carrier and every literal cap topology entry is
registered, and only the actual host is excluded from each seed guard. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition PrivateColumnPlacement RodTerminalEscapes
open scoped Classical

def mixedProducerReceiver {ι κ τ : Type} {P : Finset (Box 3)} {M a : ℕ}
    (foreign : ι → HalfOpenLatticeBox 3) (native : κ → HalfOpenLatticeBox 3)
    (cap : τ → Fin 4 → HalfOpenLatticeBox 3) (nativeK nativeGap : κ → ℕ) (capK capGap : τ → ℕ)
    (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
    (capX : ∀ i, ExteriorReceiver P M a (capK i) (capGap i) (cap i 3)) :
    ∀ i : κ ⊕ τ, ExteriorReceiver P M a (Sum.elim nativeK capK i) (Sum.elim nativeGap capGap i)
      (mixedProducerCarrier foreign native cap (mixedProducerOwn i)) := by
  intro i
  cases i with
  | inl i => exact nativeX i
  | inr i => exact capX i

section

variable {ι κ τ : Type} [Fintype κ] [Fintype τ]
  {P : Finset (Box 3)} {M a : ℕ}
  (foreignIndex : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (foreignNormal : ι → Fin 3)
  (native : κ → HalfOpenLatticeBox 3) (cap : τ → Fin 4 → HalfOpenLatticeBox 3)
  (nativeK nativeGap : κ → ℕ) (capK capGap : τ → ℕ)
  (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
  (capX : ∀ i, ExteriorReceiver P M a (capK i) (capGap i) (cap i 3))
  (nativeWindow : κ → HalfOpenLatticeBox 2) (capWindow : τ → HalfOpenLatticeBox 2)

local notation "Jmix" => mixedProducerRegistrySet (κ := κ) (τ := τ) foreignIndex
local notation "Rmix" => mixedProducerCarrier foreign native cap
local notation "normalMix" => mixedProducerNormal (κ := κ) (τ := τ) foreignNormal
local notation "ownMix" => mixedProducerOwn (ι := ι) (κ := κ) (τ := τ)
local notation "Xmix" => mixedProducerReceiver foreign native cap nativeK nativeGap capK capGap nativeX capX
local notation "windowMix" => Sum.elim nativeWindow capWindow
local notation "nativeSeed" => fun i => producerWindowSeed (nativeX i) (nativeWindow i)
local notation "capSeed" => fun i => producerWindowSeed (capX i) (capWindow i)



end

end ContinuousRectangleTilings


