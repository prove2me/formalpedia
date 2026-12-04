-- Prove2me | Theorems.hex_c5.hex_b5.Thm_ContinuousRectangleTilings_exists_actualSignedCompactReplacementFamily
-- name    : ContinuousRectangleTilings.exists_actualSignedCompactReplacementFamily
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:01:32.293706+00:00
-- url     : https://prove2.me/theorems/c5b5eeb3-f729-5fb3-873d-2717b80d2059
-- title:
--   Positive representatives for signed compact owner charges
-- statement:
--   Given the volume and two-axis conditions, choose uniform width and collar bounds. Each compact charge component then has a finite family of padded, positively tileable replacement boxes whose total owner-charge vector is the original vector or its negative, according to the selected sign.
-- source:
--   Lean project Theorems/RectangleTilingsActualCompactReplacementFamilies.lean, lines 19–127. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–168).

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
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Actual uniformly bounded positive compact replacement families

Every geometric premise for compact inverse reduction is derived from
the source's genuine radius-five endpoint atlas. The resulting components
have at most three actual cuts, their own genuine padded atomic strata,
and exactly the signed source vector at every actual coarse owner.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.exists_actualSignedCompactReplacementFamily {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℕ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) (a : ℤ) 1) :
    ∃ depth bound collar : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ (nearFactor gap width : ℕ) (F : RegulatedFaceFamily 4 nearFactor gap)
      (x : FreeBinaryShift 4) (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      10 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      (∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      (∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
        (depth : ℤ) ≤ |C.lower i - level| ∧ (depth : ℤ) ≤ |C.upper i - level|) →
      ∃ (g : Site 4) (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C (collar : ℤ)) ∧
          IsFatCompactGrid (a : ℤ) (tile D) ((B D).translate (-g)) ∧
          (actualCoreCuts F x (B D)).card ≤ 3 ∧
          (∀ i, (a : ℤ) ≤ (B D).upper i - (B D).lower i ∧
            (B D).upper i - (B D).lower i ≤ ((width + 2 * collar : ℕ) : ℤ)) ∧
          (∀ i level, level ∈ actualEndpointLevels F x 3 (B D).lower i →
            ((B D).lower i = level ∨ (a : ℤ) ≤ |(B D).lower i - level|) ∧
              ((B D).upper i = level ∨ (a : ℤ) ≤ |(B D).upper i - level|)) ∧
          FiniteRegionTiling P (B D).finsetCells ∧
          ∃ T : ActualAtomicStratum F x (B D) (actualCoreCuts F x (B D)),
            BoxEndpointsPadded (B D) T.box (a : ℤ)) ∧
        ∀ H, (∑ D ∈ S, actualCarrierVector F x P (B D).finsetCells H) =
          if positive then actualCarrierVector F x P C.finsetCells H
          else -actualCarrierVector F x P C.finsetCells H := by sorry
