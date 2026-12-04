-- Prove2me | Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
-- name    : RectangleTilingsCausalOutsideCollectorCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:13:33.470363+00:00
-- url     : https://prove2.me/theorems/d35e8a27-e365-5cdf-97c4-04f6f4a7fe85
-- title:
--   RectangleTilingsCausalOutsideCollectorCatalogue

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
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
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_93.hex_f3.Def_RectangleTilingsParkedCollectorSpatialCatalogue
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the collector's true geometry from the fixed lane envelopes and
the original normal intervals of the completed outside batches. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

/-- These facts are determined at emission, before transverse parking. -/
structure CollectorOriginalGeometry {M : ℕ+} {movie : Fin 4}
    (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound oldBound guard : ℕ) : Prop where
  normal_positive : clip.footprint.lower clip.normal < clip.footprint.upper clip.normal
  short_widths : ∀ j ≠ clip.normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ clip.footprint.upper j - clip.footprint.lower j ∧
      clip.footprint.upper j - clip.footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ)
  normal_walls :
    (clip.footprint.lower clip.normal = A.lower clip.normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ clip.footprint.lower clip.normal - A.lower clip.normal) ∧
    (clip.footprint.upper clip.normal = A.upper clip.normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper clip.normal - clip.footprint.upper clip.normal)
  far : (guard : ℤ) ≤ clip.footprint.lower clip.normal - A.lower clip.normal ∨
    (guard : ℤ) ≤ A.upper clip.normal - clip.footprint.upper clip.normal

theorem CollectorOriginalGeometry.of_transverse_translate
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorOriginalGeometry A clip cutoff minimum pad rawBound oldBound guard)
    (shift : Site 3) (hFixed : shift clip.normal = 0)
    (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint) :
    CollectorOriginalGeometry A parked cutoff minimum pad rawBound oldBound guard := by
  have hL : parked.footprint.lower parked.normal = clip.footprint.lower clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.lower clip.normal = _
    rw [hFixed, zero_add]
  have hU : parked.footprint.upper parked.normal = clip.footprint.upper clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.upper clip.normal = _
    rw [hFixed, zero_add]
  refine ⟨by simpa only [hL, hU] using G.normal_positive, ?_, ?_, ?_⟩
  · intro j hj
    have hWidth : parked.footprint.upper j - parked.footprint.lower j =
        clip.footprint.upper j - clip.footprint.lower j := by
      rw [hShape]
      change shift j + clip.footprint.upper j - (shift j + clip.footprint.lower j) = _
      omega
    rw [hWidth]
    exact G.short_widths j (hNormal ▸ hj)
  · rw [hL, hU, hNormal]
    exact G.normal_walls
  · rw [hL, hU, hNormal]
    exact G.far

/-- Moving a clip to its selected lane leaves every normal contact width unchanged. -/
theorem PeriodicMovieClip.normal_contact_of_transverse_translate
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    (bound : ℤ) (shift : Site 3) (hFixed : shift clip.normal = 0)
    (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint)
    (hDepth : clip.footprint.lower clip.normal = A.lower clip.normal ∨
        clip.footprint.upper clip.normal = A.upper clip.normal →
      bound ≤ clip.footprint.upper clip.normal - clip.footprint.lower clip.normal) :
    parked.footprint.lower parked.normal = A.lower parked.normal ∨
        parked.footprint.upper parked.normal = A.upper parked.normal →
      bound ≤ parked.footprint.upper parked.normal - parked.footprint.lower parked.normal := by
  rw [hShape, hNormal]
  change (shift clip.normal + clip.footprint.lower clip.normal = A.lower clip.normal ∨
      shift clip.normal + clip.footprint.upper clip.normal = A.upper clip.normal) →
    bound ≤ shift clip.normal + clip.footprint.upper clip.normal - (shift clip.normal + clip.footprint.lower clip.normal)
  simpa only [hFixed, zero_add] using hDepth

namespace PreselectedTransverseLanes

variable {ι κ : Type} {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)





end PreselectedTransverseLanes

namespace ProjectedArray.OutsideCellBatch

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
    {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
    {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
    {side gap margin ports : ℕ} {P : Finset (Box 4)}
    {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
    {address : Fin C.count × Fin ports ↪ τ}
    {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
    (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))





end ProjectedArray.OutsideCellBatch

end ContinuousRectangleTilings


