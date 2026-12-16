-- Prove2me | Theorems.hex_df.hex_ef.Thm_LonelyShift_endpoint
-- name    : LonelyShift.endpoint
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T17:28:55.840666+00:00
-- url     : https://prove2.me/theorems/dfefd441-26d5-5948-855d-538970fc99a3
-- title:
--   Failure at q = 2k-1 forces a large speed in the class -2M
-- statement:
--   Let $q = 2k - 1$ be prime, $|S| \le k - 1$, no speed divisible by $q$, and $M = \max S$. If no time is lonely, then every signed class mod $q$ has exactly one speed, and some $v \in S$ has $v \equiv -2M \pmod q$ and $(k - 1)v > M$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *Moving off a rational grid* (2026). These are conditional criteria for the integer-speed Lonely Runner problem: they say what a counterexample must look like at a prime modulus $q$ with $k < q \le 2k$ ($k$ runners counting the stationary one). They do not prove a new case of the conjecture, which is known up to 13 runners (Rosenfeld 2025; Trakulthongchai 2025; Sungkawichai and Trakulthongchai 2026). For related modular methods see J. Barajas and O. Serra, *The Lonely Runner with Seven Runners* (2008). Priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), Moving off a rational grid: a perturbation criterion for the Lonely Runner problem, 2026

import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Definitions.hex_f8.hex_2e.Def_LonelyShift

theorem LonelyShift.endpoint {k q M : ℕ} {S : Finset ℕ} (hk : 2 ≤ k) (hp : q.Prime) (hq : q+1 = 2*k)
    (hc : S.card ≤ k-1) (hn : ∀ v ∈ S, ¬ q ∣ v)
    (hm : M ∈ S) (hmax : ∀ v ∈ S, v ≤ M) (fail : ¬ LonelyShift.Lonely k S) :
    ∃ v ∈ S, q ∣ v + 2*M ∧ M < (k-1)*v := by sorry
