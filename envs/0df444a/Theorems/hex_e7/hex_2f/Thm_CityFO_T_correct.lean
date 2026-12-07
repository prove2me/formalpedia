-- Prove2me | Theorems.hex_e7.hex_2f.Thm_CityFO_T_correct
-- name    : CityFO.T_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:58.915139+00:00
-- url     : https://prove2.me/theorems/e72fb713-9f4c-55b2-8716-1491db447ec5
-- title:
--   Correctness of T
-- statement:
--   For every PKE $E$, the average decryption failure of $\mathsf T[E,G]$ over a uniformly random oracle $G:M\to RC$, uniform key coins and uniform message is at most the correctness error $\delta=\mathbb E_{kc}[\max_m\Pr_r[\mathsf{dec}(sk,\mathsf{enc}(pk,m;r))\ne m]]$ of $E$.
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (§3.1, correctness of T)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **Correctness of T (HHK17, §3.1).** For a uniformly random `G`, the average decryption
failure of `T[E, G]` is at most the correctness error `δ` of `E`. -/
theorem T_correct {KC RC PK SK M CT : Type} [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M]
    [DecidableEq CT] (E : PKE KC RC PK SK M CT) :
    failAvg (TF E) ≤ corrErr E := by sorry
end CityFO
