-- Prove2me | Theorems.hex_ee.hex_61.Thm_ThreePrimes_norm_lowconv_le
-- name    : ThreePrimes.norm_lowconv_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:35.408219+00:00
-- url     : https://prove2.me/theorems/ee613a2b-6c63-54bd-8154-68790c61349e
-- title:
--   A bound for μ_{≤U} * Λ_{≤V}
-- statement:
--   For all $U, V, m$, $|(\mu_{\le U} * \Lambda_{\le V})(m)| \le \log m$, where $f_{\le U}$ is $f$ restricted to $n \le U$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L167-L182

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_lowconv_le (U V m : ℕ) :
    |(low (μ : ArithmeticFunction ℝ) U * low Λ V) m| ≤ Real.log m := by sorry
