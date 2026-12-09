-- Prove2me | Theorems.hex_f5.hex_1a.Thm_TwistedTorusOddEven_thm1_g_divides_four_lam0
-- name    : TwistedTorusOddEven.thm1_g_divides_four_lam0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:13:07.899705+00:00
-- url     : https://prove2.me/theorems/f51aece2-6811-525c-9e18-e4607902fa52
-- title:
--   Thm1 g divides four lam0: Theorem 1b: If g divides 2p + 1 and g divides 2r - 2, then g divides 4*lam0(p, r)
-- statement:
--   Theorem 1b: If g divides 2p + 1 and g divides 2r - 2, then g divides 4*lam0(p, r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusOddEven.thm1_g_divides_four_lam0` from `src/lean/TwistedTorusOddEvenCore.lean` (`ARR-2026-6WA0H7QXH28DVBVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori ", AIRR.SCIENCE record ARR-2026-6WA0H7QXH28DVBVN, https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/ â€” src/lean/TwistedTorusOddEvenCore.lean#L93-L103

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem TwistedTorusOddEven.thm1_g_divides_four_lam0 (p r g : Int)
    (hq : g ∣ (2 * p + 1)) (hm : g ∣ (2 * r - 2)) :
    g ∣ (4 * lam0 p r) := by sorry
