-- Prove2me | Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
-- name    : RectangleTilingsFatFaceFrames
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:22:36.465269+00:00
-- url     : https://prove2.me/theorems/df6852a6-8c32-53e8-993e-65df4502b4e4
-- title:
--   RectangleTilingsFatFaceFrames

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_58.hex_aa.Def_RectangleTilingsFatFacePackets
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Shared face frames with enough inset to avoid all other face windows. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {V : Type*} (cell : V → HalfOpenLatticeBox 3)

/-- Both incident cells contain the full tangential window with inset
`D`. Its normal strip extends distance `D` into each cell. -/
structure FatFaceFrame (D : ℕ) where
  lowerCell : V
  upperCell : V
  axis : Fin 3
  level : ℤ
  box : HalfOpenLatticeBox 3
  lowerFace : (cell lowerCell).upper axis = level
  upperFace : (cell upperCell).lower axis = level
  boxLower : box.lower axis = level - (D : ℤ)
  boxUpper : box.upper axis = level + (D : ℤ)
  lowerDepth : (cell lowerCell).lower axis ≤ box.lower axis
  upperDepth : box.upper axis ≤ (cell upperCell).upper axis
  inset : ∀ k, k ≠ axis →
    (cell lowerCell).lower k + (D : ℤ) ≤ box.lower k ∧
    (cell upperCell).lower k + (D : ℤ) ≤ box.lower k ∧
    box.upper k + (D : ℤ) ≤ (cell lowerCell).upper k ∧
    box.upper k + (D : ℤ) ≤ (cell upperCell).upper k

namespace FatFaceFrame

variable {cell} {D : ℕ}

def owner (F : FatFaceFrame cell D) (u : Site 3) : V :=
  if u F.axis < F.level then F.lowerCell else F.upperCell

theorem owner_mem (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells) :
    u ∈ (cell (F.owner u)).cells := by
  intro k
  by_cases hside : u F.axis < F.level
  · rw [owner, if_pos hside]
    by_cases hk : k = F.axis
    · subst k
      exact ⟨F.lowerDepth.trans (hu F.axis).1, F.lowerFace ▸ hside⟩
    · have h := F.inset k hk
      have hp := hu k
      exact ⟨by omega, by omega⟩
  · rw [owner, if_neg hside]
    by_cases hk : k = F.axis
    · subst k
      exact ⟨F.upperFace ▸ le_of_not_gt hside, (hu F.axis).2.trans_le F.upperDepth⟩
    · have h := F.inset k hk
      have hp := hu k
      exact ⟨by omega, by omega⟩

theorem owner_tangent (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells)
    {k : Fin 3} (hk : k ≠ F.axis) :
    (cell (F.owner u)).lower k + (D : ℤ) ≤ u k ∧
      u k < (cell (F.owner u)).upper k - (D : ℤ) := by
  have hi := F.inset k hk
  have hp := hu k
  by_cases hside : u F.axis < F.level
  · rw [owner, if_pos hside]
    exact ⟨by omega, by omega⟩
  · rw [owner, if_neg hside]
    exact ⟨by omega, by omega⟩

theorem owner_normal_lower (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells)
    (hs : u F.axis < F.level) :
    (cell (F.owner u)).upper F.axis - (D : ℤ) ≤ u F.axis ∧
      u F.axis < (cell (F.owner u)).upper F.axis := by
  rw [owner, if_pos hs, F.lowerFace]
  exact ⟨F.boxLower ▸ (hu F.axis).1, hs⟩

theorem owner_normal_upper (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells)
    (hs : ¬ u F.axis < F.level) :
    (cell (F.owner u)).lower F.axis ≤ u F.axis ∧
      u F.axis < (cell (F.owner u)).lower F.axis + (D : ℤ) := by
  rw [owner, if_neg hs, F.upperFace]
  exact ⟨le_of_not_gt hs, F.boxUpper ▸ (hu F.axis).2⟩

private theorem upper_contact_mem (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells)
    (hD : 0 < D) : Function.update u F.axis F.level ∈ (cell F.upperCell).cells := by
  intro k
  by_cases hk : k = F.axis
  · subst k
    rw [Function.update_self, F.upperFace]
    have h := F.upperDepth
    rw [F.boxUpper] at h
    exact ⟨le_rfl, by omega⟩
  · rw [Function.update_of_ne hk]
    have hi := F.inset k hk
    have h := hu k
    exact ⟨by omega, by omega⟩

private theorem lower_contact_mem (F : FatFaceFrame cell D) {u : Site 3} (hu : u ∈ F.box.cells)
    (hD : 0 < D) : Function.update u F.axis (F.level - 1) ∈ (cell F.lowerCell).cells := by
  intro k
  by_cases hk : k = F.axis
  · subst k
    rw [Function.update_self, F.lowerFace]
    have h := F.lowerDepth
    rw [F.boxLower] at h
    exact ⟨by omega, by omega⟩
  · rw [Function.update_of_ne hk]
    have hi := F.inset k hk
    have h := hu k
    exact ⟨by omega, by omega⟩

def key (F : FatFaceFrame cell D) : V × V × Fin 3 := (F.lowerCell, F.upperCell, F.axis)

/-- Use the whole shared tangential intersection after removing a
margin of size `D` at both ends. -/
def of_sharedFace (lower upper : V) (axis : Fin 3) (level : ℤ)
    (hl : (cell lower).upper axis = level) (hu : (cell upper).lower axis = level)
    (hdL : (cell lower).lower axis ≤ level - (D : ℤ))
    (hdU : level + (D : ℤ) ≤ (cell upper).upper axis) : FatFaceFrame cell D where
  lowerCell := lower
  upperCell := upper
  axis := axis
  level := level
  box := ⟨fun k => if k = axis then level - (D : ℤ) else
      max ((cell lower).lower k) ((cell upper).lower k) + (D : ℤ),
    fun k => if k = axis then level + (D : ℤ) else
      min ((cell lower).upper k) ((cell upper).upper k) - (D : ℤ)⟩
  lowerFace := hl
  upperFace := hu
  boxLower := if_pos rfl
  boxUpper := if_pos rfl
  lowerDepth := by simpa only [if_pos rfl] using hdL
  upperDepth := by simpa only [if_pos rfl] using hdU
  inset k hk := by
    simp only [if_neg hk]
    have hl := le_max_left ((cell lower).lower k) ((cell upper).lower k)
    have hu := le_max_right ((cell lower).lower k) ((cell upper).lower k)
    have hr := min_le_left ((cell lower).upper k) ((cell upper).upper k)
    have hw := min_le_right ((cell lower).upper k) ((cell upper).upper k)
    omega

/-- Frames for distinct oriented face keys are disjoint. This also treats
multiple neighbors along one wall, since their first normal layers are
disjoint at the literal common level. -/
theorem disjoint_of_ne_key (F G : FatFaceFrame cell D)
    (hD : 0 < D) (hwidth : ∀ v k, 2 * (D : ℤ) ≤ (cell v).upper k - (cell v).lower k)
    (hcell : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells)
    (hkey : F.key ≠ G.key) :
    Disjoint F.box.cells G.box.cells := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have heq {v w : V} {p : Site 3} (hp : p ∈ (cell v).cells) (hq : p ∈ (cell w).cells) : v = w :=
    by_contra fun h => Set.disjoint_left.mp (hcell h) hp hq
  have hown := heq (F.owner_mem hu) (G.owner_mem hv)
  have haxis : F.axis = G.axis := by
    by_contra ha
    have hmid := G.owner_tangent hv ha
    rw [← hown] at hmid
    by_cases hf : u F.axis < F.level
    · have hn := F.owner_normal_lower hu hf
      omega
    · have hn := F.owner_normal_upper hu hf
      omega
  have hwide := hwidth (F.owner u) F.axis
  apply hkey
  by_cases hF : u F.axis < F.level <;> by_cases hG : u G.axis < G.level
  · have hLo : F.lowerCell = G.lowerCell := by
      simpa only [owner, if_pos hF, if_pos hG] using hown
    have hl : F.level = G.level := by
      rw [← F.lowerFace, ← G.lowerFace, hLo, haxis]
    have hp := F.upper_contact_mem hu hD
    have hq := G.upper_contact_mem hv hD
    rw [← haxis, ← hl] at hq
    have hHi := heq hp hq
    simp [key, hLo, hHi, haxis]
  · have hL := F.owner_normal_lower hu hF
    have hU := G.owner_normal_upper hv hG
    rw [← hown, ← haxis] at hU
    omega
  · have hU := F.owner_normal_upper hu hF
    have hL := G.owner_normal_lower hv hG
    rw [← hown, ← haxis] at hL
    omega
  · have hHi : F.upperCell = G.upperCell := by
      simpa only [owner, if_neg hF, if_neg hG] using hown
    have hl : F.level = G.level := by
      rw [← F.upperFace, ← G.upperFace, hHi, haxis]
    have hp := F.lower_contact_mem hu hD
    have hq := G.lower_contact_mem hv hD
    rw [← haxis, ← hl] at hq
    have hLo := heq hp hq
    simp [key, hLo, hHi, haxis]

end FatFaceFrame

/-- Positive carriers in prescribed shared frames, with each charge
identified by its literal intersection with an incident cell. -/
theorem TwoAxisCondition.exists_uniform_fatFacePacket_inFrames {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a)
    (haM : Nat.ModEq M a 1) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) :
    ∃ K : ℕ, ∀ {V : Type} (cell : V → HalfOpenLatticeBox 3)
      (F : FatFaceFrame cell (a * M)) (q : RectangleChargeRing P), q ∈ W → ∀ gap : ℕ,
      (∀ k, k ≠ F.axis →
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ F.box.upper k - F.box.lower k) →
      ∃ m ≤ K, ∃ B : Fin m → HalfOpenLatticeBox 3,
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (Pairwise fun k l => (B k).SeparatedBy (B l) (gap : ℤ)) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper j - (B k).lower j ∧
          (B k).upper j - (B k).lower j ≤ 2 * ((a * M : ℕ) : ℤ) ∧
          (a : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k, (B k).lower F.axis ≤ F.level - (a : ℤ) ∧
          F.level + (a : ℤ) ≤ (B k).upper F.axis ∧
          (a : ℤ) ∣ F.level - (B k).lower F.axis ∧
          (a : ℤ) ∣ (B k).upper F.axis - F.level) ∧
        let U := Finset.univ.biUnion fun k => (B k).finsetCells
        U ⊆ F.box.finsetCells ∧ U ⊆ (cell F.lowerCell).finsetCells ∪ (cell F.upperCell).finsetCells ∧
        FiniteRegionTiling P U ∧
        finiteRegionCharge P ((cell F.lowerCell).finsetCells ∩ U) = q ∧
        finiteRegionCharge P ((cell F.upperCell).finsetCells ∩ U) = -q := by
  obtain ⟨K, hK⟩ := hP.exists_uniform_fatFacePacket M a hMpos ha haM hM W
  refine ⟨K, fun {V} cell F q hq gap hwidth => ?_⟩
  let axes : Fin 3 ≃ Fin 3 := Equiv.swap 0 F.axis
  have haxis : axes 0 = F.axis := Equiv.swap_apply_left _ _
  obtain ⟨m, hm, B, hd, hthick, hnormal, hlanes, htile, hnegative, hpositive⟩ :=
    hK axes q hq F.level F.box.lower gap
  simp only [haxis] at hnormal hlanes hnegative hpositive
  have hgap : Pairwise fun k l => (B k).SeparatedBy (B l) (gap : ℤ) := by
    intro k l hkl
    let j := axes 1
    have hj : j ≠ F.axis := by rw [← haxis]; exact axes.injective.ne (by decide)
    let pitch : ℤ := ((a * M + M + gap : ℕ) : ℤ)
    have hp : 0 ≤ pitch := by positivity
    have separated (k l : Fin m) (h : k < l) : (B k).upper j + (gap : ℤ) ≤ (B l).lower j := by
      have hk := (hlanes k j hj).2
      have hl := (hlanes l j hj).1
      change (B k).upper j + (gap : ℤ) ≤ F.box.lower j + ((k.val : ℤ) + 1) * pitch at hk
      change F.box.lower j + (l.val : ℤ) * pitch ≤ (B l).lower j at hl
      have hcast : (k.val : ℤ) + 1 ≤ (l.val : ℤ) := by
        exact_mod_cast (Nat.succ_le_of_lt (show k.val < l.val from h))
      have hm := mul_le_mul_of_nonneg_right hcast hp
      omega
    rcases lt_or_gt_of_ne hkl with h | h
    · exact ⟨j, Or.inl (separated k l h)⟩
    · exact ⟨j, Or.inr (separated l k h)⟩
  have hbound (k : Fin m) (j : Fin 3) :
      (B k).upper j - (B k).lower j ≤ 2 * ((a * M : ℕ) : ℤ) := by
    rcases eq_or_ne j F.axis with rfl | hj
    · have hl := (hnormal k).1
      have hr := (hnormal k).2.2.2.1
      omega
    · obtain ⟨hl, hr⟩ := hlanes k j hj
      let pitch : ℤ := ((a * M + M + gap : ℕ) : ℤ)
      change F.box.lower j + (k.val : ℤ) * pitch ≤ (B k).lower j at hl
      change (B k).upper j + (gap : ℤ) ≤ F.box.lower j + ((k.val : ℤ) + 1) * pitch at hr
      rw [add_mul, one_mul] at hr
      have hM' : (M : ℤ) ≤ ((a * M : ℕ) : ℤ) := by
        exact_mod_cast (Nat.le_mul_of_pos_left M ha)
      dsimp only [pitch] at hl hr
      simp only [Nat.cast_add] at hl hr
      omega
  let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
  have hf : U ⊆ F.box.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    apply (F.box.mem_finsetCells_iff u).mpr
    intro k
    have hp := ((B j).mem_finsetCells_iff u).mp hj k
    rcases eq_or_ne k F.axis with rfl | hk
    · rw [F.boxLower, F.boxUpper]
      exact ⟨(hnormal j).1.trans hp.1, hp.2.trans_le (hnormal j).2.2.2.1⟩
    · obtain ⟨hl, hr⟩ := hlanes j k hk
      let pitch : ℕ := a * M + M + gap
      have hp' : (0 : ℤ) ≤ (j.val : ℤ) * (pitch : ℤ) := by positivity
      have hindex : j.val + 1 ≤ K := (Nat.succ_le_of_lt j.isLt).trans hm
      have hcap : ((j.val : ℤ) + 1) * (pitch : ℤ) ≤ (K : ℤ) * (pitch : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hindex) (by positivity)
      have hw := hwidth k hk
      change (↑(K * pitch) : ℤ) ≤ _ at hw
      rw [Nat.cast_mul] at hw
      change F.box.lower k + (j.val : ℤ) * (pitch : ℤ) ≤ (B j).lower k at hl
      change (B j).upper k + (gap : ℤ) ≤ F.box.lower k + ((j.val : ℤ) + 1) * (pitch : ℤ) at hr
      exact ⟨by omega, by omega⟩
  have hmar (k : Fin 3) (hk : k ≠ F.axis) :
      (cell F.lowerCell).lower k ≤ F.box.lower k ∧ (cell F.upperCell).lower k ≤ F.box.lower k ∧
      F.box.upper k ≤ (cell F.lowerCell).upper k ∧ F.box.upper k ≤ (cell F.upperCell).upper k := by
    have hi := F.inset k hk
    omega
  obtain ⟨hl, hr, hwhole⟩ := fatFacePacket_frame_intersections F.axis F.level
    (cell F.lowerCell) (cell F.upperCell) F.box U F.lowerFace F.upperFace F.lowerDepth F.upperDepth
    hmar hf
  refine ⟨m, hm, B, hd, hgap, (fun k j => ⟨(hthick k j).1, hbound k j, (hthick k j).2⟩),
    (fun k => ⟨(hnormal k).2.1, (hnormal k).2.2.1, (hnormal k).2.2.2.2⟩), hf,
    hwhole, htile, ?_, ?_⟩
  · rw [hl]
    exact hnegative
  · rw [hr]
    exact hpositive

end ContinuousRectangleTilings


