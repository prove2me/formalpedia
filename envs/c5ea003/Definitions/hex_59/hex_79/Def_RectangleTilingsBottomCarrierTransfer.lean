-- Prove2me | Definitions.hex_59.hex_79.Def_RectangleTilingsBottomCarrierTransfer
-- name    : RectangleTilingsBottomCarrierTransfer
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:54.225093+00:00
-- url     : https://prove2.me/theorems/5979c220-213a-5227-b9d1-15ceaae1a944
-- title:
--   RectangleTilingsBottomCarrierTransfer

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_ad.hex_79.Def_RectangleTilingsUniformDenseTransfer
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking

/-! Protected local transfer at an original bottom carrier's literal anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings.BottomCarrierTransfer
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open DenseDispersalPlan ProtectedRelationLayout RealizedParticleReplacement ParticleParking
open scoped Classical

def workWidth (P T M S g B₀ a : ℕ) : ℕ :=
  max (ParticleParking.threshold 1 P T M S)
    ((2 * reach (P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat)













end ContinuousRectangleTilings.BottomCarrierTransfer


