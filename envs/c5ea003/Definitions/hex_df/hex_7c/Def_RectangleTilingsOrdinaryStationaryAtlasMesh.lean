-- Prove2me | Definitions.hex_df.hex_7c.Def_RectangleTilingsOrdinaryStationaryAtlasMesh
-- name    : RectangleTilingsOrdinaryStationaryAtlasMesh
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T10:07:27.947717+00:00
-- url     : https://prove2.me/theorems/df7c6f1b-b72b-5b0f-a6bf-03b3f5eb851f
-- title:
--   RectangleTilingsOrdinaryStationaryAtlasMesh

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
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual stationary boxes and their positive complements persist
on a finer chart, and the cap and ordinary holding stock share one atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

namespace ContinuousRectangleTilings

theorem IsCoarseAtlasCut.weakenGrid {B : HalfOpenLatticeBox 3} {phase targetPhase : Site 3}
    {mesh targetMesh fat targetFat : ℕ} {j : Fin 3} {x : ℤ}
    (h : IsCoarseAtlasCut B phase mesh fat j x)
    (hMesh : targetMesh ∣ mesh) (hFat : targetFat ≤ fat)
    (hPhase : phase j ≡ targetPhase j [ZMOD (targetMesh : ℤ)]) :
    IsCoarseAtlasCut B targetPhase targetMesh targetFat j x := by
  rcases h with hLeft | hRight | ⟨hAt, hL, hU⟩
  · exact Or.inl hLeft
  · exact Or.inr (Or.inl hRight)
  · have hf := Int.ofNat_le.mpr hFat
    exact Or.inr (Or.inr ⟨(hAt.of_dvd (Int.natCast_dvd_natCast.mpr hMesh)).trans hPhase, by omega, by omega⟩)

namespace LiteralCohortTags.OrdinaryStationaryAtlas

def weakenGrid {σ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
    {phase targetPhase : Site 3} {mesh targetMesh fat targetFat width : ℕ}
    {actual : σ → Finset (Site 3)} {long : σ → Fin 3}
    (X : OrdinaryStationaryAtlas Q B phase mesh fat width actual long)
    (hMesh : targetMesh ∣ mesh) (hFat : targetFat ≤ fat)
    (hPhase : ∀ j, phase j ≡ targetPhase j [ZMOD (targetMesh : ℤ)]) :
    OrdinaryStationaryAtlas Q B targetPhase targetMesh targetFat width actual long :=
  { X with
    cuts := fun p j => ⟨(X.cuts p j).1.weakenGrid hMesh hFat (hPhase j),
      (X.cuts p j).2.weakenGrid hMesh hFat (hPhase j)⟩ }



end LiteralCohortTags.OrdinaryStationaryAtlas

namespace ProjectedArray.CausalOrdinaryArrayState

open LiteralCohortTags
open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held : ArrayBoundary P movie scale} {k : ℕ}
  (S : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held)
  {κ : Type} [Fintype κ] {B : HalfOpenLatticeBox 3} {phase : Site 3} {atlasMesh fat capWidth ordinaryWidth : ℕ}
  {capActual : κ → Finset (Site 3)} {capLong : κ → Fin 3}
  {ordinaryLong : S.catalogue.Slot → Fin 3}
  (X : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat capWidth capActual capLong)
  (Y : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase atlasMesh fat ordinaryWidth
    (fun p : S.catalogue.Slot => (S.ordinary.restrictKeys (S.catalogue.template p).carriers).footprintSupport)
    ordinaryLong)









end ProjectedArray.CausalOrdinaryArrayState
end ContinuousRectangleTilings


