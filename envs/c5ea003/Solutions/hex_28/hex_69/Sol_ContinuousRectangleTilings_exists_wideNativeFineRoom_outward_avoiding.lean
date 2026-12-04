-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wideNativeFineRoom_outward_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:05:54.834729+00:00
-- url     : https://prove2.me/submissions/dcffc293-30c2-40b7-9bb9-2ccc6387dd99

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-! Widen a fixed-aperture native exit onto an exact late regular mesh. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton







theorem wideNativeGridScale_ge (T enlargement : ℕ) : T ≤ wideNativeGridScale T enlargement := by
  simpa [wideNativeGridScale] using Nat.mul_le_mul_right T (Nat.le_add_left 1 (8 * enlargement))







private theorem wideNativeFineRoom_endpoints (T enlargement : ℕ) (fine : Site 3) (coarse : ℤ)
    (j : Fin 3) (h : fine j = wideNativeFineLabel enlargement coarse) :
    (placedGridRoom T fine).lower j =
        (gridPitch (wideNativeGridScale T enlargement)) * coarse + (12 * (enlargement : ℤ)) * T ∧
      (placedGridRoom T fine).upper j =
        (gridPitch (wideNativeGridScale T enlargement)) * coarse + (12 * (enlargement : ℤ)) * T + 3 * (T : ℤ) := by
  constructor <;>
    simp only [placedGridRoom, gridPitch, h, wideNativeFineLabel, wideNativeGridScale,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring

/-- One period of outward room suffices to hit the exact late mesh.
The returned integer is the actual coordinate of an outward fine
room side, measured in the original native orientation. -/
theorem exists_wideNativeFineRoom_outward (T enlargement : ℕ) (hT : 0 < T)
    (anchor minimum : ℤ) (reflected : Bool) :
    ∃ (coarse coordinate : ℤ), minimum ≤ coordinate ∧
      coordinate < minimum + gridPitch (wideNativeGridScale T enlargement) ∧
      ∀ (fine : Site 3) (j : Fin 3), fine j = wideNativeFineLabel enlargement coarse →
        (if reflected then (placedGridRoom T fine).upper j = anchor - coordinate
          else (placedGridRoom T fine).lower j = anchor + coordinate) := by
  let M := 4 * wideNativeGridScale T enlargement
  have hM : 0 < M := Nat.mul_pos (by decide) (hT.trans_le (wideNativeGridScale_ge T enlargement))
  have hPitch : (M : ℤ) = gridPitch (wideNativeGridScale T enlargement) := by simp [M, gridPitch]
  let shift : ℤ := (12 * (enlargement : ℤ)) * T + if reflected then 3 * (T : ℤ) else 0
  let phase : ℤ := if reflected then anchor - shift else shift - anchor
  obtain ⟨⟨q, hq⟩, hlo, hhi⟩ := roundUpMultiple_spec hM (minimum - phase)
  let coord := roundUpMultiple M (minimum - phase) + phase
  refine ⟨if reflected then -q else q, coord, ?_, ?_, ?_⟩
  · dsimp only [coord]
    omega
  · dsimp only [coord]
    omega
  · intro fine j hj
    obtain ⟨hLow, hUp⟩ := wideNativeFineRoom_endpoints T enlargement fine _ j hj
    have hCoord : coord = (M : ℤ) * q + phase := congrArg (· + phase) hq
    cases reflected with
    | false =>
      change (placedGridRoom T fine).lower j = anchor + coord
      change (placedGridRoom T fine).lower j =
        gridPitch (wideNativeGridScale T enlargement) * q + 12 * (enlargement : ℤ) * T at hLow
      rw [← hPitch] at hLow
      simp only [phase, shift, Bool.false_eq_true, if_false, add_zero] at hCoord
      omega
    | true =>
      change (placedGridRoom T fine).upper j = anchor - coord
      change (placedGridRoom T fine).upper j =
        gridPitch (wideNativeGridScale T enlargement) * (-q) + 12 * (enlargement : ℤ) * T + 3 * (T : ℤ) at hUp
      rw [← hPitch, mul_neg] at hUp
      simp only [phase, shift, if_true] at hCoord
      omega

/-- The outward fine room can also avoid a finite list of actual fine
labels. The cost is one late pitch for each candidate, independent of
the original native aperture. -/
theorem exists_wideNativeFineRoom_outward_avoiding_p2mProof_827f3b52213e (T enlargement : ℕ) (hT : 0 < T)
    (anchor minimum : ℤ) (reflected : Bool) (banned : Finset ℤ) :
    ∃ (coarse coordinate : ℤ), wideNativeFineLabel enlargement coarse ∉ banned ∧ minimum ≤ coordinate ∧
      coordinate < minimum + ((banned.card : ℤ) + 1) * gridPitch (wideNativeGridScale T enlargement) ∧
      ∀ (fine : Site 3) (j : Fin 3), fine j = wideNativeFineLabel enlargement coarse →
        (if reflected then (placedGridRoom T fine).upper j = anchor - coordinate
          else (placedGridRoom T fine).lower j = anchor + coordinate) := by
  obtain ⟨q, z, hMin, hHigh, hRoom⟩ := exists_wideNativeFineRoom_outward T enlargement hT anchor minimum reflected
  let pitch := gridPitch (wideNativeGridScale T enlargement)
  let trial (k : ℕ) : ℤ := if reflected then q - (k : ℤ) else q + (k : ℤ)
  let fine (k : ℕ) := wideNativeFineLabel enlargement (trial k)
  have hTrial : Function.Injective trial := by
    intro k l h
    cases reflected <;> simp [trial] at h <;> exact h
  have hFine : Function.Injective fine := by
    intro k l h
    apply hTrial
    have he : (8 * (enlargement : ℤ) + 1) * trial k =
        (8 * (enlargement : ℤ) + 1) * trial l := by
      exact add_right_cancel h
    exact mul_left_cancel₀ (by positivity) he
  let candidate := (Finset.range (banned.card + 1)).image fine
  have hCard : candidate.card = banned.card + 1 := by
    rw [show candidate = _ from rfl, Finset.card_image_of_injective _ hFine, Finset.card_range]
  have hPick : ∃ r ∈ candidate, r ∉ banned := by
    by_contra! h
    have he := Finset.card_le_card (show candidate ⊆ banned from fun r hr => h r hr)
    omega
  obtain ⟨r, hr, hn⟩ := hPick
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
  have hk' : k ≤ banned.card := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hPitch : 0 < pitch := by
    have h := Int.natCast_pos.mpr (hT.trans_le (wideNativeGridScale_ge T enlargement))
    simp [pitch, gridPitch]
    omega
  let coord := z + (k : ℤ) * pitch
  refine ⟨trial k, coord, hn, ?_, ?_, ?_⟩
  · exact hMin.trans (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hPitch.le))
  · have hm := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk') hPitch.le
    change z < minimum + pitch at hHigh
    change z + (k : ℤ) * pitch < minimum + ((banned.card : ℤ) + 1) * pitch
    rw [add_mul, one_mul]
    omega
  · intro far j hf
    let first : Site 3 := fun _ => wideNativeFineLabel enlargement q
    have hBase := hRoom first j rfl
    obtain ⟨hL₁, hU₁⟩ := wideNativeFineRoom_endpoints T enlargement far (trial k) j hf
    obtain ⟨hL₀, hU₀⟩ := wideNativeFineRoom_endpoints T enlargement first q j rfl
    change (placedGridRoom T far).lower j = pitch * trial k + _ at hL₁
    change (placedGridRoom T far).upper j = pitch * trial k + _ + _ at hU₁
    change (placedGridRoom T first).lower j = pitch * q + _ at hL₀
    change (placedGridRoom T first).upper j = pitch * q + _ + _ at hU₀
    cases reflected with
    | false =>
      change (placedGridRoom T first).lower j = anchor + z at hBase
      change (placedGridRoom T far).lower j = anchor + coord
      simp only [trial, Bool.false_eq_true, if_false, mul_add, coord] at hL₁ ⊢
      rw [mul_comm (k : ℤ) pitch]
      omega
    | true =>
      change (placedGridRoom T first).upper j = anchor - z at hBase
      change (placedGridRoom T far).upper j = anchor - coord
      simp only [trial, if_true, mul_sub, coord] at hU₁ ⊢
      rw [mul_comm (k : ℤ) pitch]
      omega



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wideNativeFineRoom_outward_avoiding_p2mProof_827f3b52213e := @ContinuousRectangleTilings.exists_wideNativeFineRoom_outward_avoiding_p2mProof_827f3b52213e
