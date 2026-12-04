-- Prove2me | Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
-- name    : RectangleTilingsActualPriorOrdinaryAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:23:53.249479+00:00
-- url     : https://prove2.me/theorems/69287ec1-431e-5dc8-b5bd-c5167941e84c
-- title:
--   RectangleTilingsActualPriorOrdinaryAtlas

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_df.hex_7c.Def_RectangleTilingsOrdinaryStationaryAtlasMesh
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Realize the occupied slots of the exact prior key family, and read
their physical geometry on the finer ordinary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PriorBankStock

open LiteralCohortTags
open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack : ℕ} {stock : PeriodicMovieClip M movie → Prop} {physical : Finset (Site 3)}
  (X : PriorBankStock L slack stock physical)



theorem exists_uniform_ordinaryAtlas_from_prior_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
      {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
      (slack : ℕ) (stock : PeriodicMovieClip M movie → Prop) (physical : Finset (Site 3))
      (X : PriorBankStock L slack stock physical)
      (targetMesh fat rodMinimum rawBound rodClearance : ℕ),
    let slots := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let addr (p : X.Key) : slots :=
      ⟨(X.address p, (X.parked p).normal), Finset.mem_product.mpr ⟨X.key_mem p, Finset.mem_univ _⟩⟩
    targetMesh ∣ (mesh : ℕ) → (∀ j, (0 : Site 3) j ≡ phase j [ZMOD (targetMesh : ℤ)]) →
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < gap → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ A.upper j - A.lower j) → minimum ≤ rodMinimum → minimum ≤ rodClearance →
    (∀ p : X.Key, StationaryUnaryRod A (X.original p) rodMinimum rawBound rodClearance) →
    ∃ occupied : slots → Option (PeriodicMovieClip M movie),
      (∀ p : X.Key, occupied (addr p) = some (X.parked p)) ∧
      (∀ s R, occupied s = some R ↔ ∃ p : X.Key, s = addr p ∧ R = X.parked p) ∧
      Finset.univ.biUnion (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) = physical ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) A 0 targetMesh fat (side + 2)
        (fun s => PreselectedTransverseLanes.occupiedFootprint (occupied s)) (fun s : slots => s.val.2),
        E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hm, make⟩ := PreselectedTransverseLanes.exists_positiveFixedParkingBankAtlas_forExactKeys_three hP movie
  refine ⟨minimum, hm, ?_⟩
  intro M hM τ κ mesh phase A I J obs side gap margin L slack stock physical X targetMesh fat rodMinimum rawBound rodClearance
    slots addr hMesh hPhase hSide hSlack hFat hMargin hGap hSideP hWide hMin hClear hStock
  obtain ⟨occupied, hEach, hRead, hUnion, E, hBox⟩ :=
    make M hM L fat slack rodMinimum rawBound rodClearance X.address X.key_mem X.original X.parked
      hSide hSlack hFat hMargin hGap hSideP hWide hMin hClear hStock X.literalShape X.nested X.inset
  refine ⟨occupied, hEach, hRead, hUnion.trans X.cover, E.weakenGrid hMesh le_rfl ?_, hBox⟩
  exact fun j => (hPhase j).symm

end ContinuousRectangleTilings.ProjectedArray.PriorBankStock


