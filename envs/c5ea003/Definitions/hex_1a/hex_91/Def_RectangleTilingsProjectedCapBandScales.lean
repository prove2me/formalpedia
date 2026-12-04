-- Prove2me | Definitions.hex_1a.hex_91.Def_RectangleTilingsProjectedCapBandScales
-- name    : RectangleTilingsProjectedCapBandScales
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:43:56.963565+00:00
-- url     : https://prove2.me/theorems/1a916db0-30b7-5e44-b9d1-98442969d2ae
-- title:
--   RectangleTilingsProjectedCapBandScales

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_a7.hex_ef.Def_RectangleTilingsProjectedNativeStage
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours

/-! A cap band budget includes the entire normal extent of the two cap
families and the cost of separating their actual lateral envelopes. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours

structure ProjectedCapBandScales (M fine : ℕ+)
    (nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ)
    (out lead guard depth earlyGap collectorLateral collectorNormal : ℕ) where
  margin : ℕ
  geometryGap : ℕ
  middleGap : ℕ
  marginAligned : (fine : ℕ) ∣ margin
  marginFloor : 3 * (fine : ℕ) + capFat ≤ margin
  geometryGuard : guard ≤ geometryGap
  geometryEarly : earlyGap ≤ geometryGap
  middleGuard : guard ≤ middleGap

namespace ProjectedCapBandScales

variable {M fine : ℕ+}
  {nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ}
  {out lead guard depth earlyGap collectorLateral collectorNormal : ℕ}

variable (S : ProjectedCapBandScales M fine nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth
  out lead guard depth earlyGap collectorLateral collectorNormal)

def allowanceFor (rods : ℕ) : ℕ :=
  (rods + 1) * ((capHeight + lead + out + rodBound + 2 * S.geometryGap + 1) * (M : ℕ))

def bandSpan (rods : ℕ) : ℕ :=
  (M : ℕ) * (columnMin + S.allowanceFor rods)

def sideReach : ℤ :=
  reach rodCount fine rodBound wide S.geometryGap +
    ((2 * (fine : ℕ) + 3 * (fine : ℕ) + wide + S.margin : ℕ) : ℤ) + 3 * (fine : ℤ) + wide

def nativeRim : ℕ := (S.sideReach + (guard : ℤ)).toNat + 3 * (fine : ℕ)

def normalGuard : ℕ := capDepth + S.bandSpan rodCount + guard + depth

def normalSize : ℕ := 2 * S.bandSpan rodCount + S.middleGap + collectorNormal

def transverseSize : ℕ :=
  collectorLateral + 2 * (fine : ℕ) +
    (2 * reach rodCount fine rodBound wide S.geometryGap + (wide : ℤ) + 2 * (S.margin : ℤ)).toNat +
    (2 * S.sideReach + (guard : ℤ)).toNat + 4 * (fine : ℕ)









end ProjectedCapBandScales

def projectedCapBandScales (M fine : ℕ+)
    (nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth : ℕ)
    (out lead guard depth earlyGap collectorLateral collectorNormal : ℕ) :
    ProjectedCapBandScales M fine nativeCount rodCount rodBound capHeight wide capFat columnMin capDepth
      out lead guard depth earlyGap collectorLateral collectorNormal := by
  let margin := (fine : ℕ) * (3 * (fine : ℕ) + capFat + 1)
  have hmul := Nat.mul_le_mul_right (3 * (fine : ℕ) + capFat + 1) (show 1 ≤ (fine : ℕ) from fine.pos)
  have hMargin : 3 * (fine : ℕ) + capFat ≤ margin := by
    dsimp only [margin]
    rw [one_mul] at hmul
    omega
  exact ⟨margin, guard + earlyGap, guard + out, dvd_mul_right _ _, hMargin,
    Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.le_add_right _ _⟩

end ContinuousRectangleTilings


