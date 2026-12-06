-- Prove2me | Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial
-- name    : ssc_csp_absorbs_polynomial
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:52.215321+00:00
-- url     : https://prove2.me/theorems/f4d4683b-7ed1-5acf-b2bc-d8405431c8d3
-- title:
--   Polynomial input factors are absorbed by the stated CSP exponent
-- statement:
--   For $n\ge 2$, $(n+2)^d\leq 2^{32dn/\sqrt{\log_2 n}}$. This explicit inequality lets polynomial bounds in an incidence encoding be absorbed with a uniform constant in the exponent.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 2.2, time-bound normalization, p. 4

import Definitions.hex_69.hex_63.Def_SscTensor

theorem ssc_csp_absorbs_polynomial (n d : ℕ) (hn : 2 ≤ n) :
    (((n+2:ℕ):ℝ)^d) ≤ (2:ℝ)^((32 * (d:ℝ)) * Ssc.cspExponent n) := by sorry
