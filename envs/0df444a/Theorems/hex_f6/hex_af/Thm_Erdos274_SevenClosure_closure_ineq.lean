-- Prove2me | Theorems.hex_f6.hex_af.Thm_Erdos274_SevenClosure_closure_ineq
-- name    : Erdos274.SevenClosure.closure_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:41.402361+00:00
-- url     : https://prove2.me/theorems/f6aff1a6-2432-5535-a889-d534a6fe90b8
-- title:
--   Seven Closure: closure ineq
-- statement:
--   **The apex-charging criterion.**  See the module docstring.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenClosure.lean#L72-L305
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenClosure.lean#L72-L305

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenClosure
open Set ExpWeight ApexCharging
open scoped ENNReal
variable {ι κ : Type*} [Fintype ι] {r : ι → ℝ≥0∞}
variable [DecidableEq ι]

theorem Erdos274.SevenClosure.closure_ineq (hr : ∀ k, r k ≠ ⊤) (hr0 : ∀ k, r k ≠ 0) (hPm : W r univ ≠ ⊤)
    {i j : ι} (hij : i ≠ j) {t : ℕ} (ht : 1 ≤ t) (F : Finset (ι → ℕ))
    {H₀ A B : Finset (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (ι → ℕ)))
    (hne : H₀.Nonempty)
    {J J₇₈ : Finset κ} (hJ : J₇₈ ⊆ J) (hd l : κ → ι → ℕ)
    (hhd : ∀ p ∈ J, hd p ∈ up (H₀ : Set (ι → ℕ)))
    (hCB : ∀ p ∈ J, Pi.single j 1 ≤ l p ∨ Pi.single i t ≤ l p ∨ ∃ f ∈ F, f ≤ l p)
    (h78 : ∀ p ∈ J₇₈, Pi.single j 1 ≤ l p ∨ Pi.single i t ≤ l p)
    (hinj : Set.InjOn (fun p ↦ hd p + l p) J)
    (hA : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single j 1 → hd p ∈ A)
    (hB : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single i t → hd p ∈ B)
    (ν a₇ a₈ : ℝ≥0∞)
    (hν : ν ≤ ∑ p ∈ J, w r (hd p + l p))
    (ha : a₇ + a₈ ≤ ∑ p ∈ J₇₈, w r (hd p + l p))
    (hLO : W r (up (H₀ : Set (ι → ℕ))) ≤ W r univ * ν)
    (hLOA : W r (up (A : Set (ι → ℕ))) ≤ W r univ * a₇)
    (hLOB : W r (up (B : Set (ι → ℕ))) ≤ W r univ * a₈)
    (hγ1 : ∑ m ∈ Finset.Ico 1 t, r i ^ m ≤ 1)
    (hγ : r i ^ t ≤ r j * r i ^ t + r j * ∑ m ∈ Finset.Ico 1 t, r i ^ m) :
    2 * r i ^ t + r i ^ t * W r univ * r i ^ t * r j + 1 + W r univ * r i ^ t * r j
      ≤ r i ^ t * W r univ * (r i ^ t + r j)
        + W r univ * (r i ^ t + r j + ∑ f ∈ F, w r f) := by sorry
