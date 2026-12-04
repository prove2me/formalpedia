-- Prove2me | Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
-- name    : RectangleTilingsUniformProjectedPhaseSpine
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T10:16:33.507415+00:00
-- url     : https://prove2.me/theorems/afac1214-0307-52bf-b041-c2cc5ed0a7dc
-- title:
--   RectangleTilingsUniformProjectedPhaseSpine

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_55.hex_fd.Def_RectangleTilingsBilateralInsetCapProducerGuards
import Definitions.hex_53.hex_d5.Def_RectangleTilingsSelectedMixedNativeCapProducerGeometry
import Definitions.hex_09.hex_82.Def_RectangleTilingsRealizedBilateralCapRelayGeometry
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_6c.hex_ce.Def_RectangleTilingsRealizedBilateralCapRelaySelection
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_1c.hex_ae.Def_RectangleTilingsProjectedSpineLateScales
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Construct the complete projected phase wrapper from raw bounded
physical boxes and the actual reserved continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

structure ActualPositivePhaseSpine {ι : Type} (P : Finset (Box 3))
    (A : HalfOpenLatticeBox 3) (lo hi : ℤ) (M fine : ℕ) (grid : Site 3)
    (physical outside : Finset (Site 3)) (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (count earlyGap : ℕ) where
  key : Type
  finite : Fintype key
  W : key → HalfOpenLatticeBox 3
  card : @Fintype.card key finite ≤ count
  positive : @PositivePhaseSpine key finite P A lo hi M fine grid physical outside W
  clearance : ∀ r ∈ J, ∀ i, (W i).SeparatedBy (foreign r) (earlyGap : ℤ)



end ContinuousRectangleTilings


