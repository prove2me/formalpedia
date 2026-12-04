-- Prove2me | solution 1 for ContinuousRectangleTilings.PeriodicMovieClip.singleMove_movieFirstEndpoints
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:14:52.336797+00:00
-- url     : https://prove2.me/submissions/5a53076f-172a-4d3e-97c3-29a0564e1d9b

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
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! In movie-first coordinates, a projected stationary box is the
movie prism over its two literal lateral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings





theorem phaseLateralEquiv_spec (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie) (j : Fin 2) :
    movie.succAbove (axis.succAbove (phaseLateralEquiv movie axis e hMovie j)) =
      (movie.succAbove axis).succAbove (e j.succ) :=
  (exists_phaseLateralCoordinate movie axis e hMovie j).choose_spec



theorem projected_stationary_phase_movieFirst (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).reindex e =
      tailPrismBox time height (phaseLateralBox B axis (phaseLateralEquiv movie axis e hMovie)) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e 0)) = time
      rw [hMovie, extrudedBox_normal_lower]
    · change (extrudedBox movie time height B).lower ((movie.succAbove axis).succAbove (e k.succ)) =
        B.lower (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_lower]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e 0)) = time + (height : ℤ)
      rw [hMovie, extrudedBox_normal_upper]
    · change (extrudedBox movie time height B).upper ((movie.succAbove axis).succAbove (e k.succ)) =
        B.upper (axis.succAbove (phaseLateralEquiv movie axis e hMovie k))
      rw [← phaseLateralEquiv_spec movie axis e hMovie k, extrudedBox_transverse_upper]



end ContinuousRectangleTilings

end

/-! Read the actual input and translated output cut boxes in the
movie-first chart. The two time contacts and their guaranteed gap
follow from the literal slot length. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

theorem singleMove_movieFirstEndpoints_p2mProof_0b1fbcc59c99 (source : PeriodicMovieClip M movie)
    (shift : Site 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height before after : ℕ)
    (minimum bound gap depth : ℕ)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound)
    (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal,
      A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j) :
    let axis := source.normal
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let B := phaseLateralBox A axis f
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box source.axis).reindex e
    let output := (projectedLatticeBox R.box source.axis).reindex e
    input.SeparatedBy output (gap : ℤ) ∧
    ∀ b : Bool, let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      ∀ j : Fin 2, B.lower j + (depth : ℤ) ≤ H.lower j.succ ∧
        H.upper j.succ + (depth : ℤ) ≤ B.upper j := by
  intro axis e f B L R input output
  have hIn : input = tailPrismBox time before (phaseLateralBox source.footprint axis f) :=
    projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) time before source.footprint
  have hOut : output = tailPrismBox (time + (height : ℤ) - (after : ℤ)) after
      (phaseLateralBox (source.footprint.translate shift) axis f) :=
    projected_stationary_phase_movieFirst movie axis e (phaseMovieFirstEquiv_spec movie axis) _ _ _
  rw [hIn, hOut]
  have ht : ((before + after + gap : ℕ) : ℤ) ≤ (height : ℤ) := Int.ofNat_le.mpr hTime
  push_cast at ht
  have hN₁ : (minimum : ℤ) ≤ before := Int.ofNat_le.mpr hBefore.1
  have hB₁ : (before : ℤ) ≤ bound := Int.ofNat_le.mpr hBefore.2
  have hN₂ : (minimum : ℤ) ≤ after := Int.ofNat_le.mpr hAfter.1
  have hB₂ : (after : ℤ) ≤ bound := Int.ofNat_le.mpr hAfter.2
  constructor
  · refine ⟨0, Or.inl ?_⟩
    change time + (before : ℤ) + (gap : ℤ) ≤ time + (height : ℤ) - (after : ℤ)
    omega
  · intro b
    cases b
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change time ≤ time ∧ time ≤ time + (before : ℤ) ∧ time + (before : ℤ) ≤ time + (height : ℤ)
        omega
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change (minimum : ℤ) ≤ time + (before : ℤ) - time ∧ time + (before : ℤ) - time ≤ (bound : ℤ)
          omega
        · exact hWidth (axis.succAbove (f k)) (Fin.succAbove_ne _ _)
      · change (time = time ∨ _) ∧ (time + (before : ℤ) = time + (height : ℤ) ∨
          (gap : ℤ) ≤ time + (height : ℤ) - (time + (before : ℤ)))
        exact ⟨Or.inl rfl, Or.inr (by omega)⟩
      · intro j
        exact hMargin (axis.succAbove (f j)) (Fin.succAbove_ne _ _)
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change time ≤ time + (height : ℤ) - (after : ℤ) ∧
          time + (height : ℤ) - (after : ℤ) ≤ time + (height : ℤ) - (after : ℤ) + (after : ℤ) ∧
          time + (height : ℤ) - (after : ℤ) + (after : ℤ) ≤ time + (height : ℤ)
        omega
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change (minimum : ℤ) ≤ time + (height : ℤ) - (after : ℤ) + (after : ℤ) -
            (time + (height : ℤ) - (after : ℤ)) ∧
            time + (height : ℤ) - (after : ℤ) + (after : ℤ) - (time + (height : ℤ) - (after : ℤ)) ≤ (bound : ℤ)
          omega
        · let q := axis.succAbove (f k)
          have h := hWidth q (Fin.succAbove_ne _ _)
          change (minimum : ℤ) ≤ shift q + source.footprint.upper q - (shift q + source.footprint.lower q) ∧
            shift q + source.footprint.upper q - (shift q + source.footprint.lower q) ≤ (bound : ℤ)
          omega
      · change (time + (height : ℤ) - (after : ℤ) = time ∨ (gap : ℤ) ≤ time + (height : ℤ) - (after : ℤ) - time) ∧
          (time + (height : ℤ) - (after : ℤ) + (after : ℤ) = time + (height : ℤ) ∨ _)
        exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
      · intro j
        exact hMoved (axis.succAbove (f j)) (Fin.succAbove_ne _ _)

end ContinuousRectangleTilings.PeriodicMovieClip

end

theorem solution : type_of% @ContinuousRectangleTilings.PeriodicMovieClip.singleMove_movieFirstEndpoints_p2mProof_0b1fbcc59c99 := @ContinuousRectangleTilings.PeriodicMovieClip.singleMove_movieFirstEndpoints_p2mProof_0b1fbcc59c99
