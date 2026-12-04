-- Prove2me | Definitions.hex_4f.hex_9d.Def_RectangleTilingsOrdinaryRegistryBankClearance
-- name    : RectangleTilingsOrdinaryRegistryBankClearance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:03:32.02441+00:00
-- url     : https://prove2.me/theorems/4f9d8d2e-bf1e-5e53-bffc-250b86133513
-- title:
--   RectangleTilingsOrdinaryRegistryBankClearance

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_dd.hex_0a.Def_RectangleTilingsReflectedActualUniformEventInputs
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_bf.hex_33.Def_RectangleTilingsForwardSuffixGapReadback
import Definitions.hex_91.hex_02.Def_RectangleTilingsRealizedScheduledEventReadback
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance

/-! Actual earlier cap lanes and ordinary lanes share the fixed bank.
The local recoding registry keeps the same chosen destinations. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical







namespace PreselectedTransverseLanes

variable {τ κ ι σ : Type} {M : ℕ+} {movie : Fin 4} {P : Finset (Box 4)} {scale : ℕ}
  {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)

theorem destination_clear_of_originalRegistry {p : τ × Fin 3} (hp : p.1 ∈ I)
    {dest B : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (hBox : ∃ j ∈ J, B.IsNestedIn (O j)) : dest.SeparatedBy B (gap : ℤ) := by
  obtain ⟨j, hj, hBox⟩ := hBox
  have h := (L.clears_obstacles p hp j hj).mono_endpoints (fun t => ⟨(hDest t).1, (hDest t).2.2⟩)
  exact (h.symm.mono_endpoints (fun t => ⟨(hBox t).1, (hBox t).2.2⟩)).symm

theorem destinations_clear_of_distinctAddresses {p q : τ × Fin 3} (hp : p.1 ∈ I) (hq : q.1 ∈ I) (hne : p ≠ q)
    {dest before : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (hBefore : before.IsNestedIn (L.box q)) : dest.SeparatedBy before (gap : ℤ) := by
  have h := (L.separated (Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩) hne).mono_endpoints (fun t => ⟨(hDest t).1, (hDest t).2.2⟩)
  exact (h.symm.mono_endpoints (fun t => ⟨(hBefore t).1, (hBefore t).2.2⟩)).symm

theorem destination_clear_recodeRegistry {p : τ × Fin 3} (hp : p.1 ∈ I)
    {dest : HalfOpenLatticeBox 3} (hDest : dest.IsNestedIn (L.box p))
    (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3) (held : ArrayBoundary P movie scale)
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (key : σ → τ)
    (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
    (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
    (hFixed : ∀ q ∈ fixed, key q ∈ I ∧ key q ≠ p.1 ∧
      (clip q).footprint.IsNestedIn (L.box (key q, (clip q).normal))) :
    ∀ q ∈ OrdinaryRecodingRegistry.keys nativeKeys held fixed,
      dest.SeparatedBy (OrdinaryRecodingRegistry.box native held clip q) (gap : ℤ) := by
  rintro (q | (q | q)) hq
  · exact L.destination_clear_of_originalRegistry hp hDest
      (hNative q (Finset.inl_mem_disjSum.mp hq))
  · exact L.destination_clear_of_originalRegistry hp hDest
      (hHeld q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)))
  · obtain ⟨hKey, hn, hIn⟩ := hFixed q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    exact L.destinations_clear_of_distinctAddresses hp hKey (fun h => hn ((congrArg Prod.fst h).symm)) hDest hIn

end PreselectedTransverseLanes
end ContinuousRectangleTilings


