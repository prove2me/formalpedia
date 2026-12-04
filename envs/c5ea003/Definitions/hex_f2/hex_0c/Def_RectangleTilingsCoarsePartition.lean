-- Prove2me | Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
-- name    : RectangleTilingsCoarsePartition
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:50.358538+00:00
-- url     : https://prove2.me/theorems/f20ce155-645f-5d59-bf42-9b525db76963
-- title:
--   RectangleTilingsCoarsePartition

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_17.hex_76.Def_RectangleTilingsRegulatedCover
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2b.hex_80.Def_RectangleTilingsCoarseBoxes

set_option autoImplicit false

namespace ContinuousRectangleTilings

instance {d : ℕ} : TopologicalSpace (HalfOpenLatticeBox d) := ⊥

instance {d : ℕ} : DiscreteTopology (HalfOpenLatticeBox d) := ⟨rfl⟩

namespace RegulatedFaceFamily

variable {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)

/-- The retained box that owns the given site of the orbit. -/
noncomputable def boxAt (x : FreeBinaryShift d) (u : Site d) : HalfOpenLatticeBox d :=
  ((F.cover x).retainedBoxAt u).2

/-- The retained box depends on a single bounded window of marker colors. -/
theorem boxAt_eq_of_code_agreement (x y : FreeBinaryShift d) (u : Site d)
    (h : ∀ t, CoordinateDistLE (F.colors * F.radius + 3 * (F.scale + F.room)) t u →
      F.code x t = F.code y t) :
    F.boxAt x u = F.boxAt y u := by
  apply congrArg Prod.snd
  apply (F.cover x).retainedBoxAt_eq_of_local_agreement (F.cover y) u rfl
  · intro s hs
    change (∃ k, F.code x s = some k) ↔ ∃ k, F.code y s = some k
    rw [h s (hs.mono (Nat.le_add_left _ _))]
  · intro s _ hs
    exact (F.adjustment x).box_congr_color (F.code y) F.colors s (fun t ht =>
      h t (ht.triangle hs))
  · intro s _ hs
    change (F.code x s).getD 0 = (F.code y s).getD 0
    rw [h s (hs.mono (Nat.le_add_left _ _))]

theorem continuous_boxAt (u : Site d) : Continuous (fun x => F.boxAt x u) := by
  classical
  let R := F.colors * F.radius + 3 * (F.scale + F.room)
  let W := (latticeCube d R).image (fun z => u + z)
  let N (x : FreeBinaryShift d) : Set (FreeBinaryShift d) :=
    ⋂ t ∈ W, {y | F.code y t = F.code x t}
  have hN (x : FreeBinaryShift d) : IsOpen (N x) :=
    isOpen_biInter_finset fun t _ => (F.code_isClopen t (F.code x t)).2
  have hxN (x : FreeBinaryShift d) : x ∈ N x :=
    Set.mem_iInter₂.mpr fun _ _ => rfl
  have hconst (x y : FreeBinaryShift d) (hy : y ∈ N x) : F.boxAt x u = F.boxAt y u := by
    apply F.boxAt_eq_of_code_agreement
    intro t ht
    have hz : t - u ∈ latticeCube d R := (coordinateDistLE_iff_sub_mem_cube t u).mp ht
    have htw : t ∈ W := Finset.mem_image.mpr ⟨t - u, hz, by abel⟩
    exact (Set.mem_iInter₂.mp hy t htw).symm
  apply continuous_def.mpr
  intro V _
  have he : (fun x => F.boxAt x u) ⁻¹' V =
      ⋃ x ∈ (fun x => F.boxAt x u) ⁻¹' V, N x := by
    ext y
    constructor
    · intro hy
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hxN y⟩
    · intro hy
      obtain ⟨x, hx, hy'⟩ := Set.mem_iUnion₂.mp hy
      change F.boxAt x u ∈ V at hx
      change F.boxAt y u ∈ V
      rwa [← hconst x y hy']
  rw [he]
  exact isOpen_biUnion fun x _ => hN x

theorem boxAt_contains (x : FreeBinaryShift d) (u : Site d) : u ∈ (F.boxAt x u).cells :=
  ((F.cover x).retainedBoxAt_siteChart_spec u).2

private theorem boxAt_retained (x : FreeBinaryShift d) (u : Site d) :
    (F.cover x).retainedBoxAt u ∈ (F.cover x).retainedBoxes :=
  ((F.cover x).retainedBoxAt_spec u).1

theorem boxAt_agrees_on_box (x : FreeBinaryShift d) {u v : Site d}
    (hv : v ∈ (F.boxAt x u).cells) : F.boxAt x v = F.boxAt x u := by
  let C := F.cover x
  have he := (C.existsUnique_retainedBox v).unique
    ⟨F.boxAt_retained x v, F.boxAt_contains x v⟩ ⟨F.boxAt_retained x u, hv⟩
  exact congrArg Prod.snd he

theorem boxAt_translate (g : Site d) (x : FreeBinaryShift d) (u : Site d) :
    F.boxAt (shiftFree g x) (g + u) = (F.boxAt x u).translate g := by
  change ((F.cover (shiftFree g x)).retainedBoxAt (g + u)).2 =
    (g + ((F.cover x).retainedBoxAt u).1, (F.boxAt x u).translate g).2
  apply congrArg (Prod.snd : Site d × HalfOpenLatticeBox d → HalfOpenLatticeBox d)
  apply (F.cover x).retainedBoxAt_translate (F.cover (shiftFree g x)) g u rfl
  · intro s
    change s ∈ (F.adjustment x).markers ↔ g + s ∈ (F.adjustment (shiftFree g x)).markers
    rw [F.adjustment_equivariant]
    simp only [FaceAdjustment.markers, Set.mem_setOf_eq, FaceAdjustment.translated, shift]
    rw [show g + s - g = s by abel]
  · intro s _
    change (F.adjustment (shiftFree g x)).box F.colors (g + s) =
      ((F.adjustment x).box F.colors s).translate g
    rw [F.adjustment_equivariant]
    have he := (F.adjustment x).box_translated g F.colors (g + s)
    rw [show g + s - g = s by abel] at he
    apply HalfOpenLatticeBox.ext
    · simpa [HalfOpenLatticeBox.translate, add_comm] using he.1
    · simpa [HalfOpenLatticeBox.translate, add_comm] using he.2
  · intro s _
    change (F.adjustment (shiftFree g x)).priority (g + s) = (F.adjustment x).priority s
    rw [F.adjustment_equivariant]
    simp only [FaceAdjustment.priority, FaceAdjustment.translated, shift]
    rw [show g + s - g = s by abel]

theorem boxAt_width (x : FreeBinaryShift d) (u : Site d) (i : Fin d) :
    (gap : ℤ) < (F.boxAt x u).upper i - (F.boxAt x u).lower i ∧
      (F.boxAt x u).upper i - (F.boxAt x u).lower i ≤ 3 * (F.scale : ℤ) := by
  have he : 6 * (F.adjustment x).coverRadius ≤ (F.adjustment x).radius :=
    (Nat.le_add_right _ _).trans F.distance_le
  refine ⟨(F.ready x).retained_width_lower he F.gap_lt_width
    (F.boxAt_retained x u) (F.boxAt_contains x u) i, ?_⟩
  exact ((F.ready x).retained_width_upper (F.boxAt_retained x u) i).trans
    (by exact_mod_cast F.width_le)

theorem boxAt_levels_separated (x : FreeBinaryShift d) {u v : Site d}
    (huv : CoordinateDistLE (nearFactor * F.scale) v u)
    {i : Fin d} {a b : ℤ}
    (ha : a = (F.boxAt x u).lower i ∨ a = (F.boxAt x u).upper i)
    (hb : b = (F.boxAt x v).lower i ∨ b = (F.boxAt x v).upper i)
    (hab : a ≠ b) : (gap : ℤ) < |a - b| :=
  (F.ready x).retained_levels_separated F.distance_le F.gap_lt_width
    (F.boxAt_retained x u) (F.boxAt_retained x v) (F.boxAt_contains x u)
    (F.boxAt_contains x v) huv ha hb hab

end RegulatedFaceFamily



end ContinuousRectangleTilings


