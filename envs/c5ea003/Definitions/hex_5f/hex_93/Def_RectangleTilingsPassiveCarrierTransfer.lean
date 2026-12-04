-- Prove2me | Definitions.hex_5f.hex_93.Def_RectangleTilingsPassiveCarrierTransfer
-- name    : RectangleTilingsPassiveCarrierTransfer
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:41:15.969163+00:00
-- url     : https://prove2.me/theorems/5f936a60-eba6-52de-b06a-e311755fa410
-- title:
--   RectangleTilingsPassiveCarrierTransfer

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
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Treat a retained stationary square as one literal local transfer. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours RealizedParticleReplacement MultiDenseTransferChain

theorem stationarySquare_positiveStage {P : Finset (Box 3)} (a : ℕ) (p : Site 2)
    (height H : ℕ) (start : ℤ) (hH : height ≤ H) :
    PositiveBoundaryStage P (square a p).finsetCells
      (Boundary.single a p height) (Boundary.single a p height) ∅ start H := by
  let S := Boundary.single a p height
  have hFit : S.Fits (square a p).finsetCells H := by
    intro u hu
    have he : u = p := Finset.mem_singleton.mp hu
    subst u
    exact ⟨hH, Finset.Subset.rfl⟩
  refine ⟨hFit, hFit, Finset.empty_subset _, S.prefix_tail_disjoint start H, by simp, ?_⟩
  unfold stageRegion
  rw [Finset.empty_union, S.reserves_of_stationary start H (fun u hu => (hFit u hu).1),
    Boundary.single_footprints, Finset.sdiff_self]
  exact FiniteRegionTiling.empty P

/-- A singleton waiting column is itself a local transfer. Its box is
the original square, and its input and output types agree literally. -/
def stationarySquareTransfer (P : Finset (Box 3)) (M : ℕ+) (a : ℕ) (p : Site 2)
    (height H : ℕ) (hH : height ≤ H) (hPeriod : (M : ℕ) ∣ H) :
    BoundaryTransfer P M (a := a) (square a p).finsetCells where
  dense := Boundary.single a p height
  sparse := Boundary.single a p height
  duration := H
  period := hPeriod
  gather start := ⟨_, stationarySquare_positiveStage a p height H start hH,
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩⟩
  disperse start := ⟨_, stationarySquare_positiveStage a p height H start hH,
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩⟩
  inventory := rfl



end ContinuousRectangleTilings


