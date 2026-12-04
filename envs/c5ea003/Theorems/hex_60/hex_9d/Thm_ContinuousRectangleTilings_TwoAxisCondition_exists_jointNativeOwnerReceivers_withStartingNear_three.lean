-- Prove2me | Theorems.hex_60.hex_9d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_jointNativeOwnerReceivers_withStartingNear_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:11:41.112012+00:00
-- url     : https://prove2.me/theorems/609d49d9-09f8-5934-8ed2-9d3a9d4f1a41
-- title:
--   Common receiver bounds for ordinary and starting native owners
-- statement:
--   For a three-dimensional palette with the two-axis condition, the theorem chooses common period, scale, outlet-count and aperture bounds for the ordinary and starting-owner receiver branches. Under the prescribed clearance, phase and exit-track hypotheses, each owner has a receiver in its assigned ambient box. For a starting owner the chosen collar, direct region and continuation appear in the same literal omitted inventory.
-- source:
--   Lean project Theorems/RectangleTilingsJointNativeOwnerReceivers.lean, lines 90–540. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_82.hex_bf.Def_RectangleTilingsJointNativeOwnerReceivers
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_59.hex_d1.Def_RectangleTilingsOrdinaryNativeOwnerNode
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_01.hex_66.Def_RectangleTilingsNativeNodeSlots
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose one compatible family of actual ordinary and starting native outlets. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 20000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open LiteralCohortTags RectilinearNetworkSkeleton



namespace ContinuousRectangleTilings.NativeOwnerReceiver

variable {Q : Finset (Box 3)} {M a K N gap height T mesh outerDepth : ℕ}
  {anchor : Site 3} {side : Fin 3 → Bool} {guard : HalfOpenLatticeBox 3}





end ContinuousRectangleTilings.NativeOwnerReceiver

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_jointNativeOwnerReceivers_withStartingNear_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum periodicFat : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K nativeAperture clearance : ℕ, 2 ≤ nativeAperture ∧ 0 < clearance ∧
      ∀ gap height : ℕ, clearance ≤ gap → a * M + gap ≤ height →
      ∀ {ι J : Type} [Fintype J]
        (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (F G : ↥S → HalfOpenLatticeBox 3) (f L : ↥S → Fin 3 → ℕ) (s : ↥S → Fin 3 → Bool)
        (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
        (cut : Slot S level len start top → ℤ),
      let I := Slot S level len start top
      let D := ↥(startingCollarSlots S level len start top)
      let own := eventOwner S level len start top
      let dir := LiteralCohortTags.axis S level len start top
      let mode (v : ↥S) := eventMode S level len start top v.val
      let anchor (v : ↥S) := openCornerAnchor (F v) (s v)
      ∀ (X : ∀ t : I, FixedApertureBentExit J banned T pad minSpan turnMargin extra
        (F (own t)) (f (own t)) (L (own t)) (s (own t)) (dir t) (cut t))
        (coarse : I → Site 3) (enlargement aperture landingDepth outerDepth margin : ℕ)
        (need : Fin 3 → ℕ) (slack : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      let travel := extra + 4 * T + landingDepth
      let required := ((((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M a K gap : ℕ) : ℤ)
      let slots (v : ↥S) := ↥(nativeNodeSlots S level len start top v)
      let Y (v : ↥S) (t : slots v) := transportNativeOwnerExit X
        ((mem_nativeNodeSlots S level len start top).mp t.property)
      let old (v : ↥S) := ((mode v).nativeObstacle (anchor v) (s v) (f v) (L v) : Set (Site 3)) ∪
        {x | ∃ t : slots v, x ∈ (Y v t).native.bentTrackCells (Y v t).far (openCornerTurnAxis (dir t.val))}
      let ready (v : ↥S) (N : NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v)) :=
        let before := nativeBeforeLanding N.box (s v 2) N.cut
        (∀ x ∈ old v, if s v 2 then N.cut + 1 ≤ x 2 else x 2 + 1 < N.cut) ∧
        (∀ t : slots v, (T : ℤ) ≤ (nativeDeliveryEnd before T (Y v t).far (s v 2)).2 -
          (nativeDeliveryEnd before T (Y v t).far (s v 2)).1) ∧
        ∀ t : slots v, Disjoint (nativeDeliveryCollar before T (Y v t).far (s v 2)).cells (old v)
      nativeAperture ≤ aperture → aperture ≤ T → aperture ≤ pad → 0 < minSpan → 0 < turnMargin →
      (∀ v j, aperture ≤ f v j ∧ f v j + aperture ≤ L v j) →
      (∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ)) →
      (∀ t, aperture ≤ (X t).native.span) →
      (∀ t, let v := own t
        let r := (openCornerReach (f v) (L v) (openCornerTurnAxis (dir t)) : ℤ)
        r + (aperture : ℤ) ≤ cut t ∧ cut t + (X t).turn + 3 * (T : ℤ) ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → let v := own t
        let r := (openCornerReach (f v) (L v) j : ℤ)
        let z := if j = dir t then r + ((X t).native.span : ℤ) else cut t + ((X t).turn : ℤ)
        r + (aperture : ℤ) + wing ≤ z + (T : ℤ) ∧ z + 2 * (T : ℤ) + wing + aperture ≤ r + extra) →
      (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) →
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => coarse t j) →
      (∀ j, blockedCohortMeshLabels (Finset.univ : Finset ↥S) F T j ⊆ banned j) →
      required < (margin : ℤ) → a * M + gap ≤ landingDepth → margin ≤ landingDepth → mesh ≤ margin →
      (∀ v, ∀ j ≠ (2 : Fin 3), (margin : ℤ) ≤ (openCornerReach (f v) (L v) j : ℤ)) →
      (∀ v j, openCornerAmbientLo (anchor v) (s v) (G v) j = 0 ∨
        openCornerAmbientLo (anchor v) (s v) (G v) j ≤ -(aperture : ℤ) - (mesh : ℤ)) →
      (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + travel + (aperture : ℤ) + mesh +
        (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi (anchor v) (s v) (G v) j) →
      (∀ i : D, ∀ j, periodicFat ≤ f (own i.val) j ∧ periodicFat ≤ need j) →
      (∀ i : D, ∀ j, f (own i.val) j + need j + endpointAvoidanceWidth 24 M nativeAperture +
        (aperture + slack) ≤ L (own i.val) j) →
      ∃ (R : ∀ v, NativeOwnerReceiver Q M a K gap height T mesh outerDepth (anchor v) (s v) (G v))
        (C : D → StartingColumnCollar),
        let path (t : I) := (X t).nativePathCore (R (own t)).box wing (R (own t)).cut
        (∀ v, (R v).site.required ≤ required) ∧
        (∀ v j, (openCornerReach (f v) (L v) j : ℤ) + 1 ≤ (R v).hi j) ∧
        (∀ v j, (R v).box.upper j - (R v).box.lower j ≤
          (openCornerReach (f v) (L v) j : ℤ) + travel + 2 * (aperture : ℤ) + 2 * mesh) ∧
        (∀ v, if s v 2 then (landingDepth : ℤ) ≤ (R v).cut - (R v).box.lower 2
          else (landingDepth : ℤ) ≤ (R v).box.upper 2 - (R v).cut) ∧
        (∀ v, ready v (R v)) ∧
        (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).box.lower j ≤ (placedGridRoom mesh (coarse t)).lower j ∧
          (placedGridRoom mesh (coarse t)).upper j ≤ (R (own t)).box.upper j) ∧
        (∀ v, mode v ≠ .startingParked → (R v).omitted =
          (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ∪
          (nativeNodeSlots S level len start top v).biUnion path) ∧
        (∀ i, let v := own i.val
          (R v).omitted = ((C i).original.footprint.finsetCells ∪ (C i).directBase ∪ (C i).remainingG) ∪ path i.val) ∧
        (∀ i, let v := own i.val
          C i = ⟨anchor v, s v, f v, L v, (C i).collarWidth, (C i).extensionWidth⟩) ∧
        (∀ i, (C i).extensionWidth 0 = (C i).extensionWidth 1) ∧
        (∀ i j, let w := (![(C i).extensionWidth 0, (C i).collarWidth 0, (C i).collarWidth 1] : Fin 3 → ℕ) j
          need j ≤ w ∧ (M : ℕ) ∣ w ∧ f (own i.val) j + w + slack ≤ L (own i.val) j) ∧
        (∀ (i : D) j, let v := own i.val
          (((R v).lo j = 0 ∧ openCornerAmbientLo (anchor v) (s v) (G v) j = 0) ∨
            (R v).lo j + (aperture : ℤ) ≤ 0)) ∧
        (∀ v, mode v ≠ .startingParked →
          (∀ t : slots v, path t.val ⊆ (R v).box.finsetCells ∧
            Disjoint ((mode v).nativeTerminals (anchor v) (s v) (f v) (L v)) (path t.val)) ∧
          (Pairwise fun t u : slots v => Disjoint (path t.val) (path u.val)) ∧
          (mode v).nativeTerminals (anchor v) (s v) (f v) (L v) ⊆ (R v).box.finsetCells) ∧
        (∀ i : D, let v := own i.val
          wing ≤ (X i.val).native.span →
          (R v).omitted ⊆ (R v).box.finsetCells ∧
          Disjoint ((C i).original.footprint.finsetCells ∪ (C i).directBase ∪ (C i).remainingG) (path i.val)) := by sorry
