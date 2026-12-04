-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_lateBufferedRunPackets_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:20:20.228381+00:00
-- url     : https://prove2.me/submissions/6bb38c15-36a9-4785-9828-c05d101a2d13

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_34.hex_5f.Def_RectangleTilingsUniformRunPackets
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_45.hex_50.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_lateBuffered_orientedRunPacket_four

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_lateBufferedRunPackets_four_p2mProof_0590d4f902bd
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ (normal : TransverseMovieAxis movie) (basePadding margin bound clearance : ℕ),
      baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal.val normal.property) →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (minimum : ℤ) + 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper normal.val - A.lower normal.val →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (NonspanningOrientedRunPacket P A B movie normal.val M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band forward
        buffer gapFloor guard sideBound padding) := by
  classical
  let sample : TransverseMovieAxis movie := ⟨movie.succAbove 0, Fin.succAbove_ne _ _⟩
  have h (j : TransverseMovieAxis movie) := hP.exists_lateBuffered_orientedRunPacket_four movie j.val j.property
  choose threshold hThreshold derive using h
  let choices : Finset (TransverseMovieAxis movie) := Finset.univ
  refine ⟨choices.sup threshold, (hThreshold sample).trans_le (Finset.le_sup (Finset.mem_univ sample)), ?_⟩
  intro M hM hThreshold floor
  have hGate (j : TransverseMovieAxis movie) : threshold j ≤ (M : ℕ) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ j)).trans hThreshold
  choose g side count width hg hFloorG hFloorA ha build using fun j => derive j M hM (hGate j) floor
  let minimum := choices.sup g
  let K := choices.sup count
  let sideBound := choices.sup width
  let sizes := choices.image side
  have hSizes : sizes.Nonempty := ⟨side sample, Finset.mem_image_of_mem side (Finset.mem_univ sample)⟩
  let a := sizes.min' hSizes
  have hMin (j : TransverseMovieAxis movie) : g j ≤ minimum := Finset.le_sup (Finset.mem_univ j)
  have hK (j : TransverseMovieAxis movie) : count j ≤ K := Finset.le_sup (Finset.mem_univ j)
  have hWidth (j : TransverseMovieAxis movie) : width j ≤ sideBound := Finset.le_sup (Finset.mem_univ j)
  have hA (j : TransverseMovieAxis movie) : a ≤ side j :=
    sizes.min'_le _ (Finset.mem_image_of_mem side (Finset.mem_univ j))
  have hPosA : 0 < a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change 0 < sizes.min' hSizes
    rw [← he]; exact ha j
  have hAFloor : floor ≤ a := by
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp (sizes.min'_mem hSizes)
    change floor ≤ sizes.min' hSizes
    rw [← he]; exact hFloorA j
  refine ⟨minimum, a, K, sideBound, (hg sample).trans_le (hMin sample),
    (hFloorG sample).trans (hMin sample), hAFloor, hPosA, fun gapFloor => ?_⟩
  choose pad build using fun j => build j gapFloor
  let padding := choices.sup pad
  have hPad (j : TransverseMovieAxis movie) : pad j ≤ padding := Finset.le_sup (Finset.mem_univ j)
  refine ⟨padding, fun guard buffer hb => ?_⟩
  choose base build using fun j => build j guard buffer hb
  let baseMinimum := choices.sup base
  have hBase (j : TransverseMovieAxis movie) : base j ≤ baseMinimum := Finset.le_sup (Finset.mem_univ j)
  refine ⟨baseMinimum, ?_⟩
  intro j basePadding margin bound clearance hBasePad hClear A B hGeom hWide hLong bottom top band
    hStart hEnd hLo hHi forward hAllowed
  have hLower : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (pad j : ℤ) ≤ B.lower movie := by
    split_ifs at hLo ⊢ with he
    · exact hLo
    · have hp := Int.ofNat_le.mpr (hPad j); omega
  have hUpper : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (pad j : ℤ) ≤ band.upper := by
    split_ifs at hHi ⊢ with he
    · exact hHi
    · have hp := Int.ofNat_le.mpr (hPad j); omega
  have hLong' : 2 * (g j : ℤ) + 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper j.val - A.lower j.val := by
    have hm := Int.ofNat_le.mpr (hMin j); omega
  obtain ⟨R⟩ := build j basePadding margin bound clearance ((hBase j).trans hBasePad) hClear A B
    (hGeom.weaken (hMin j) le_rfl le_rfl) hWide hLong' bottom top band hStart hEnd hLower hUpper forward hAllowed
  exact ⟨R.weaken (hA j) (Nat.mul_le_mul_left 2 (hK j)) le_rfl (hWidth j) (hPad j)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_lateBufferedRunPackets_four_p2mProof_0590d4f902bd := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_lateBufferedRunPackets_four_p2mProof_0590d4f902bd
