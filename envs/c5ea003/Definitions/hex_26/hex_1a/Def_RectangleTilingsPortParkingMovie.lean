-- Prove2me | Definitions.hex_26.hex_1a.Def_RectangleTilingsPortParkingMovie
-- name    : RectangleTilingsPortParkingMovie
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:31.022397+00:00
-- url     : https://prove2.me/theorems/261a6767-29c5-5d5a-9f33-99aaca72e5d5
-- title:
--   RectangleTilingsPortParkingMovie

import Mathlib.Data.List.GetD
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
import Mathlib.Data.Nat.Find
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_99.hex_39.Def_RectangleTilingsFarPortParking
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! The positive join between local dispersal and far parking. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle ParticleRestGaps

/-- Append actual stages at their shared cut through a positive
periodic join. The original holes and literal upper boundary are retained. -/
theorem exists_append_positiveBoundaryStage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {a H K : ℕ} {base : Finset (Site 2)} {S U V T : Boundary a}
        {X Y : Finset (Site 3)} {start : ℤ},
      C ≤ a → M ∣ H → PhaseMatched M U V →
      PositiveBoundaryStage P base S U X start H →
      PositiveBoundaryStage P base V T Y (start + (H : ℤ)) K →
      PositiveBoundaryStage P base S (T.shiftHeight H) (X ∪ Y) start (H + K) := by
  obtain ⟨C, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a H K base S U V T X Y start ha hH hPhase hLeft hRight
  have hFits (x : Site 2) (hx : x ∈ U.anchors) : U.height x ≤ H := (hLeft.outputFits x hx).1
  have h := hJoin M hM a U V start H 0 ha hFits hH (dvd_zero M) hPhase
  rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFits, Nat.add_zero] at h
  exact hLeft.append hRight h

/-- A far-transport stage after the local dispersals can be kept in
one protected block. Its hole-free join preserves the absorption sites. -/
theorem exists_protectedPortBlock_appendParking_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {a : ℕ} {base : HalfOpenLatticeBox 2} (b : ProtectedPortBlock P M base a)
        (source out target : Boundary a) (H : ℕ), C ≤ a → (M : ℕ) ∣ H →
      PhaseMatched (M : ℕ) b.parked source →
      PositiveBoundaryStage P base.finsetCells source out ∅ b.finish H →
      PhaseMatched (M : ℕ) out target →
      ∃ extended : ProtectedPortBlock P M base a,
        extended.start = b.start ∧ extended.absorptionHeight = b.absorptionHeight ∧
        extended.dispersalHeight = b.dispersalHeight + H ∧
        extended.input = b.input ∧ extended.holes = b.holes ∧
        extended.parked = out.shiftHeight b.dispersalHeight ∧
        PhaseMatched (M : ℕ) extended.parked target := by
  obtain ⟨C, hJoin⟩ := exists_append_positiveBoundaryStage_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base b source out target H ha hH hPhase hFar hOut
  have hFar' : PositiveBoundaryStage P base.finsetCells source out ∅
      (b.start + (b.absorptionHeight : ℤ) + (b.dispersalHeight : ℤ)) H := by
    simpa only [ProtectedPortBlock.finish, ProtectedPortBlock.height, Nat.cast_add, add_assoc] using hFar
  have hDispersed : PositiveBoundaryStage P base.finsetCells b.dispersalInput
      (out.shiftHeight b.dispersalHeight) ∅ (b.start + (b.absorptionHeight : ℤ))
      (b.dispersalHeight + H) := by
    simpa only [Finset.empty_union] using hJoin M hM ha b.dispersalPeriod hPhase b.dispersal hFar'
  let extended : ProtectedPortBlock P M base a :=
    { b with
      dispersalHeight := b.dispersalHeight + H
      parked := out.shiftHeight b.dispersalHeight
      dispersalPeriod := dvd_add b.dispersalPeriod hH
      dispersal := hDispersed }
  exact ⟨extended, rfl, rfl, rfl, rfl, rfl, rfl, hOut.shiftHeight_left b.dispersalPeriod⟩

end ContinuousRectangleTilings.ParticleBoundaryStages


