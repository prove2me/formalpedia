-- Prove2me | Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
-- name    : RectangleTilingsProjectedPhaseInputs
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:53:25.063429+00:00
-- url     : https://prove2.me/theorems/e69fe5ca-4817-5c39-8bd4-5ea8dc6884bc
-- title:
--   RectangleTilingsProjectedPhaseInputs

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_93.hex_67.Def_RectangleTilingsPositiveSpinePhysicalReadback
import Definitions.hex_1a.hex_91.Def_RectangleTilingsProjectedCapBandScales
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The raw projected inputs to a literal phase slot. The marked
continuing subfamily stays fixed while native and cap cells are selected. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

variable {κ ι : Type} [Fintype κ]

structure ProjectedPhaseInputs (A : HalfOpenLatticeBox 3) (raw : κ → HalfOpenLatticeBox 3)
    (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3) (normal helper : ι → Fin 3)
    (lo hi : ℤ) (grid : Site 3) (M fine minimum physicalBound rodBound earlyGap : ℕ)
    (guard transverseSize normalSize : ℤ) : Prop where
  ambientOrder : ∀ j, A.lower j ≤ A.upper j
  lower : A.lower 0 ≤ lo
  upper : hi ≤ A.upper 0
  phase : hi ≡ lo [ZMOD (M : ℤ)]
  normalRoom : normalSize ≤ hi - lo
  transverseRoom : ∀ j : Fin 2, transverseSize ≤ A.upper j.succ - A.lower j.succ
  rawNest : ∀ i, (raw i).IsNestedIn A
  rawSize : ∀ i j, (minimum : ℤ) ≤ (raw i).upper j - (raw i).lower j ∧
    (raw i).upper j - (raw i).lower j ≤ (physicalBound : ℤ)
  rawWalls : ∀ i j, ((raw i).lower j = A.lower j ∨ guard ≤ (raw i).lower j - A.lower j) ∧
    ((raw i).upper j = A.upper j ∨ guard ≤ A.upper j - (raw i).upper j)
  rawPair : Pairwise fun i k => (raw i).SeparatedBy (raw k) guard
  rawForeign : ∀ i r, r ∈ J → (raw i).SeparatedBy (foreign r) guard
  foreignNest : ∀ r ∈ J, (foreign r).IsNestedIn A
  foreignWidth : ∀ r ∈ J, ∀ j ≠ normal r, (foreign r).upper j - (foreign r).lower j ≤ (rodBound : ℤ)
  foreignWalls : ∀ r ∈ J, ∀ j ≠ normal r,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (foreign r).lower j ∧
    (foreign r).upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  continuingSub : I ⊆ J
  continuingPeriod : ∀ r ∈ I, helper r ≠ 0 ∧ (M : ℤ) ∣ (foreign r).upper (helper r) - (foreign r).lower (helper r)
  continuingPair : (I : Set ι).PairwiseDisjoint fun r => (foreign r).finsetCells
  continuingCuts : ∀ r ∈ I, ∀ j : Fin 2,
    (foreign r).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
    (foreign r).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine
  continuingCap : ∀ r ∈ I,
    (((foreign r).upper 0 ≤ A.lower 0 ∨ lo ≤ (foreign r).lower 0) ∨
      (foreign r).lower 0 ≤ A.lower 0 ∧ lo ≤ (foreign r).upper 0) ∧
    (((foreign r).upper 0 ≤ hi ∨ A.upper 0 ≤ (foreign r).lower 0) ∨
      (foreign r).lower 0 ≤ hi ∧ A.upper 0 ≤ (foreign r).upper 0)

namespace ProjectedPhaseInputs

variable {A : HalfOpenLatticeBox 3} {raw : κ → HalfOpenLatticeBox 3}
  {J I : Finset ι} {foreign : ι → HalfOpenLatticeBox 3} {normal helper : ι → Fin 3}
  {lo hi : ℤ} {grid : Site 3} {M fine minimum physicalBound rodBound earlyGap : ℕ}
  {g transverseSize normalSize : ℤ}







end ProjectedPhaseInputs

end ContinuousRectangleTilings


