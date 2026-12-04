-- Prove2me | Definitions.hex_4c.hex_34.Def_RectangleTilingsAdic
-- name    : RectangleTilingsAdic
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:42.641185+00:00
-- url     : https://prove2.me/theorems/4c34fcf8-9773-5bc4-9e2f-ae2304f248ad
-- title:
--   RectangleTilingsAdic

import Mathlib.Tactic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The q-adic parity configuration

The arithmetic construction used for a compact free orbit closure. The base
`q` need not be prime. The depth of a nonzero lattice point is the first
positive exponent for which it leaves the coordinatewise divisibility kernel.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def AdicDivisible {d : ℕ} (q k : ℕ) (u : Site d) : Prop :=
  ∀ i, ((q ^ k : ℕ) : ℤ) ∣ u i

instance adicDivisibleDecidable {d : ℕ} (q k : ℕ) (u : Site d) :
    Decidable (AdicDivisible q k u) := by
  unfold AdicDivisible
  infer_instance

theorem adicDivisible_zero {d : ℕ} (q k : ℕ) : AdicDivisible q k (0 : Site d) :=
  fun _ => dvd_zero _









@[simp] theorem adicDivisible_neg_iff {d : ℕ} (q k : ℕ) (u : Site d) :
    AdicDivisible q k (-u) ↔ AdicDivisible q k u := by
  simp only [AdicDivisible, Pi.neg_apply, dvd_neg]



theorem exists_adic_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q) {u : Site d} (hu : u ≠ 0) :
    ∃ k : ℕ, ¬ AdicDivisible q k u := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi0 : u i ≠ 0 := hi
  refine ⟨(u i).natAbs + 1, ?_⟩
  intro h
  have hd : q ^ ((u i).natAbs + 1) ∣ (u i).natAbs :=
    Int.natCast_dvd.mp (h i)
  have hle : q ^ ((u i).natAbs + 1) ≤ (u i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hi0) hd
  have hlt : (u i).natAbs < q ^ ((u i).natAbs + 1) := by
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by omega : 1 < q))
  exact (not_le_of_gt hlt) hle

noncomputable def adicDepth {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (u : Site d) : ℕ :=
  if hu : u = 0 then 0 else Nat.find (exists_adic_exit q hq hu)

@[simp] theorem adicDepth_zero {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    adicDepth q hq (0 : Site d) = 0 := by simp [adicDepth]

theorem adicDepth_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q) {u : Site d} (hu : u ≠ 0) :
    ¬ AdicDivisible q (adicDepth q hq u) u := by
  simpa only [adicDepth, dif_neg hu] using Nat.find_spec (exists_adic_exit q hq hu)

theorem adicDepth_divisible_before {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hk : k < adicDepth q hq u) : AdicDivisible q k u := by
  classical
  by_cases hu : u = 0
  · subst u
    exact adicDivisible_zero q k
  · have hlt : k < Nat.find (exists_adic_exit q hq hu) := by
      simpa only [adicDepth, dif_neg hu] using hk
    exact not_not.mp (Nat.find_min (exists_adic_exit q hq hu) hlt)

theorem adicDepth_eq_of_first_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hexit : ¬ AdicDivisible q k u)
    (hbefore : ∀ l < k, AdicDivisible q l u) : adicDepth q hq u = k := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hexit (adicDivisible_zero q k)
  rw [adicDepth, dif_neg hu]
  apply (Nat.find_eq_iff _).mpr
  exact ⟨hexit, fun l hl => not_not.mpr (hbefore l hl)⟩









@[simp] theorem adicDepth_neg {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (u : Site d) :
    adicDepth q hq (-u) = adicDepth q hq u := by
  by_cases hu : u = 0
  · subst u
    simp
  · apply adicDepth_eq_of_first_exit q hq
    · simpa only [adicDivisible_neg_iff] using adicDepth_exit q hq hu
    · intro l hl
      exact (adicDivisible_neg_iff q l u).mpr (adicDepth_divisible_before q hq hl)

def adicParity (k : ℕ) : Bool := decide (k % 2 = 1)



noncomputable def adicConfiguration {d : ℕ} (q : ℕ) (hq : 2 ≤ q) : Site d → Bool :=
  fun u => adicParity (adicDepth q hq u)

@[simp] theorem adicConfiguration_zero {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    adicConfiguration q hq (0 : Site d) = false := by simp [adicConfiguration, adicParity]





/-- A point having one coordinate exactly `q^k` and all others zero. -/
def adicPoint {d : ℕ} (q k : ℕ) (i : Fin d) : Site d :=
  Pi.single i ((q ^ k : ℕ) : ℤ)













end ContinuousRectangleTilings


