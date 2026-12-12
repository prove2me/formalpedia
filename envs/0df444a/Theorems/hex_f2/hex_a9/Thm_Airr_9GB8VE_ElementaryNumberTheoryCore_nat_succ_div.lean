-- Prove2me | Theorems.hex_f2.hex_a9.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_nat_succ_div
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.nat_succ_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:23.676669+00:00
-- url     : https://prove2.me/theorems/f2a953e2-386c-5b37-a405-193eb6b69b2a
-- title:
--   Nat succ div (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.nat_succ_div` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L953-L984

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.nat_succ_div (n p : Nat) (hp : 0 < p) :
    (n + 1) / p = n / p + if p ∣ (n + 1) then 1 else 0 := by sorry
