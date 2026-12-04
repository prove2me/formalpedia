-- Prove2me | Theorems.hex_6a.hex_97.Thm_ContinuousRectangleTilings_exists_orientedActualPaddedWideGuards_with_length_bounds
-- name    : ContinuousRectangleTilings.exists_orientedActualPaddedWideGuards_with_length_bounds
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:19:00.794235+00:00
-- url     : https://prove2.me/theorems/6a974c87-c6d4-59d7-a2e4-b7f8473f0a26
-- title:
--   Oriented guard boxes and wide exits for an actual event band
-- statement:
--   Given the original separated four-dimensional holes and a chosen ordinary event band, the theorem constructs periodic native extension lengths, disjoint projected guards and fixed-aperture bent exits for the literal event slots in either orientation. The chosen distant room labels avoid both local and external bans and the paths fit the stated width and travel bounds.
-- source:
--   Lean project Theorems/RectangleTilingsOrientedPaddedWideGuards.lean, lines 13–133. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Joint wide native geometry for either direction of the literal original movie band. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open LiteralCohortTags

theorem ContinuousRectangleTilings.exists_orientedActualPaddedWideGuards_with_length_bounds
    (M : ℕ+) (T pad fat enlargement countBound width externalCount : ℕ)
    (wallReserve collarReserve landingDepth outerDepth : ℕ)
    (hFat : 0 < fat) (hFT : fat ≤ T) (hPad : fat ≤ pad) (hReserve : wallReserve < fat) :
    let mesh := wideNativeGridScale T enlargement
    let wing := wideNativeGridWing T enlargement
    let banBound := countBound * width + externalCount
    let extra := paddedWideLandingBudget T enlargement fat (2 * countBound) banBound
    let travel := extra + 4 * T + landingDepth
    let near := fat + mesh
    let margin := max fat collarReserve
    let radius := 2 * width + margin + (M : ℕ) + travel + fat + mesh + outerDepth + near
    ∀ {ι : Type} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (I : Finset ι)
      (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (reverse : Bool)
      (minimum clearance : ℕ) (blocked : Fin 3 → Finset ℤ),
    I.card ≤ countBound → 14 * T + 3 * pad ≤ minimum →
    2 * (radius + 2 * mesh) + 1 ≤ clearance → radius + 4 * mesh ≤ clearance →
    band.upper - band.lower ≤ (clearance : ℤ) →
    (∀ j ≠ movie, 2 * ((radius : ℤ) + 2 * mesh) + 1 ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum width clearance (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ)) →
    (∀ j, (blocked j).card ≤ externalCount) →
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let V := ↥S
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := if reverse then (band.lower + band.upper) - ((B p).lower movie + (len p : ℤ))
      else (B p).lower movie
    let slots := Slot S level len band.lower band.upper
    let F (v : V) := projectedLatticeBox (B v.val) movie
    let f (v : V) (j : Fin 3) := ((F v).upper j - (F v).lower j).toNat
    let owner := eventOwner S level len band.lower band.upper
    let axis := LiteralCohortTags.axis S level len band.lower band.upper
    let ambient := projectedLatticeBox A movie
    let banned (j : Fin 3) := blockedCohortMeshLabels (Finset.univ : Finset V) F T j ∪ blocked j
    ∃ (L : V → Fin 3 → ℕ) (s : V → Fin 3 → Bool) (G : V → HalfOpenLatticeBox 3),
      let reach (v : V) (j : Fin 3) :=
        openCornerReach (f v) (L v) j + travel + fat + mesh + if j = 2 then outerDepth else 0
      let cut (t : slots) := ((openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) + fat + wing : ℕ) : ℤ)
      (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + fat ≤ L v j ∧ f v j + collarReserve ≤ L v j) ∧
      (∀ v j, L v j < f v j + margin + M) ∧
      (∀ v, (F v).IsNestedIn (G v) ∧ (G v).IsNestedIn ambient) ∧
      (∀ v j, IsCoarseAtlasCut ambient 0 mesh fat j ((G v).lower j) ∧ IsCoarseAtlasCut ambient 0 mesh fat j ((G v).upper j)) ∧
      (∀ v j, let a := openCornerAnchor (F v) (s v)
        (openCornerAmbientLo a (s v) (G v) j = 0 ∧ openCornerAmbientLo a (s v) ambient j = 0) ∨
          openCornerAmbientLo a (s v) (G v) j ≤ -(fat : ℤ) - (mesh : ℤ)) ∧
      (∀ v j, (reach v j : ℤ) ≤ openCornerAmbientHi (openCornerAnchor (F v) (s v)) (s v) (G v) j) ∧
      (∀ v j, if s v j then ambient.lower j + (fat : ℤ) ≤ (G v).lower j
        else (G v).upper j + (fat : ℤ) ≤ ambient.upper j) ∧
      (∀ v j, (if s v j then (G v).upper j = ambient.upper j else (G v).lower j = ambient.lower j) →
        openCornerAmbientLo (openCornerAnchor (F v) (s v)) (s v) (G v) j = 0) ∧
      (∀ v j, (F v).lower j - (G v).lower j ≤ (radius : ℤ) + 2 * mesh ∧
        (G v).upper j - (F v).upper j ≤ (radius : ℤ) + 2 * mesh) ∧
      (Pairwise fun v u => (G v).SeparatedBy (G u) 1) ∧
      let J := Fin ((banBound + Fintype.card slots + 1) * (8 * enlargement + 1) + Fintype.card slots)
      ∃ (X : ∀ t, FixedApertureBentExit J banned T pad (wing + fat) fat extra
          (F (owner t)) (f (owner t)) (L (owner t)) (s (owner t)) (axis t) (cut t))
        (coarse : slots → Site 3),
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) ∧
        (∀ t, cut t + ((X t).turn : ℤ) + 3 * (T : ℤ) ≤
          (openCornerReach (f (owner t)) (L (owner t)) (openCornerTurnAxis (axis t)) : ℤ) + extra) ∧
        (∀ t, (wallReserve : ℤ) < cut t) ∧
        ∀ t j, j ≠ (2 : Fin 3) →
          let r := (openCornerReach (f (owner t)) (L (owner t)) j : ℤ)
          let z := if j = axis t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
          r + (fat : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + fat ≤ r + extra := by sorry
