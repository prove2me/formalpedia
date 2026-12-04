-- Prove2me | Theorems.hex_bd.hex_97.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_scheduled_splitLowerRunPacket_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:05:25.060187+00:00
-- url     : https://prove2.me/theorems/bd971ea4-bb95-5477-a11b-e174526c1762
-- title:
--   Scheduled lower packets for a split long run
-- statement:
--   Produce a positive scheduled lower packet for a long run with a periodic normal split. Its ports meet the actual lower time face, fit the early count and width bounds and keep the normal buffer alternatives, transverse wall guards and support-group separation.
-- source:
--   Lean project Theorems/RectangleTilingsActualSplitLowerRun.lean, lines 13–158. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_03.hex_06.Def_RectangleTilingsSplitLongRunExport
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Construct the reflected split packet at the actual inward face. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_scheduled_splitLowerRunPacket_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∀ floor : ℕ,
      ∃ minimum a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ minimum ≤ a ∧
      ∀ gapFloor : ℕ, ∃ moviePadding : ℕ,
      ∀ guard : ℕ, ∃ baseMinimum : ℕ,
      ∀ (A B : HalfOpenLatticeBox 4) (bottom top basePadding margin bound clearance buffer : ℕ)
        (band : EventInterval),
        0 < buffer → baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
        DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hn) →
        (∀ j ≠ normal, j ≠ movie → (bound : ℤ) < A.upper j - A.lower j) →
        2 * (max minimum buffer : ℤ) + (M : ℤ) ≤ B.upper normal - B.lower normal →
        let start := directionalRunWindowLower A B movie band
        let finish := directionalRunWindowUpper A B movie band
        A.lower movie ≤ start → finish ≤ A.upper movie →
        runBandLower A movie bottom band ≤ start → finish ≤ runBandUpper A movie top band →
        start + (moviePadding : ℤ) ≤ B.lower movie →
        (finish = B.upper movie ∨ B.upper movie + (moviePadding : ℤ) ≤ finish) →
        ∃ Q : ScheduledRunPortPacket P A B movie normal M bottom top
            (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band,
          (∀ p, (Q.port p).lower normal < (Q.port p).upper normal ∧
            (M : ℤ) ∣ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p, (Q.port p).lower movie = start) ∧
          (∀ p, (buffer : ℤ) ≤ (Q.port p).lower normal - A.lower normal ∨
            (buffer : ℤ) ≤ A.upper normal - (Q.port p).upper normal) ∧
          (∀ p,
            ((Q.port p).lower normal = B.lower normal ∨ (buffer : ℤ) ≤ (Q.port p).lower normal - B.lower normal) ∧
            ((Q.port p).upper normal = B.upper normal ∨ (buffer : ℤ) ≤ B.upper normal - (Q.port p).upper normal)) ∧
          (∀ p j, j ≠ normal → (Q.port p).upper j - (Q.port p).lower j ≤
            2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
          (∀ p, (minimum : ℤ) ≤ (Q.port p).upper normal - (Q.port p).lower normal) ∧
          (∀ p j, j ≠ normal → j ≠ movie →
            (gapFloor : ℤ) ≤ (Q.port p).lower j - A.lower j ∧
            (gapFloor : ℤ) ≤ A.upper j - (Q.port p).upper j) ∧
          (Pairwise fun p q => (Q.port p).SeparatedBy (Q.port q) (gapFloor : ℤ)) ∧
          (∃ G : RunPortSupportGroups Q.port movie normal guard, G.HasBoundedFootprints moviePadding) ∧
          ∃ (tangent : Fin 4), tangent ≠ normal ∧ tangent ≠ movie ∧
          ∃ (left right : ℕ) (e : Fin Q.count ≃ Fin left ⊕ Fin right),
            ∀ j k, (Q.port (e.symm (Sum.inl j))).upper tangent + (guard : ℤ) ≤
              (Q.port (e.symm (Sum.inr k))).lower tangent := by sorry
