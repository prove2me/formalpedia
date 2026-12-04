-- Prove2me | Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
-- name    : RectangleTilingsActualSpineRestoreGroupedPhysical
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T10:35:07.768921+00:00
-- url     : https://prove2.me/theorems/62236909-4974-5d8c-91dd-ecd7f4ffccfd
-- title:
--   RectangleTilingsActualSpineRestoreGroupedPhysical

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
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_93.hex_67.Def_RectangleTilingsPositiveSpinePhysicalReadback
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The grouped held rooms are used for geometric selection. Their
already positive interiors restore the original literal physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



def ActualPositivePhaseSpine.restore_physical
    {ι : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {lo hi : ℤ} {M fine : ℕ} {grid : Site 3}
    {physical grouped outside : Finset (Site 3)}
    {J : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {count earlyGap : ℕ}
    (H : ActualPositivePhaseSpine P A lo hi M fine grid grouped outside J foreign count earlyGap)
    (hSub : physical ⊆ grouped) (hAway : Disjoint outside grouped)
    (hPatch : FiniteRegionTiling P (grouped \ physical)) :
    ActualPositivePhaseSpine P A lo hi M fine grid physical outside J foreign count earlyGap := by
  letI : Fintype H.key := H.finite
  exact ⟨H.key, H.finite, H.W, H.card, H.positive.restore_physical hSub hAway hPatch, H.clearance⟩

end ContinuousRectangleTilings


