-- Prove2me | Theorems.hex_db.hex_7e.Thm_BoundedPrimeGap_H_50
-- name    : BoundedPrimeGap.H_50
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-07T13:28:54.422307+00:00
-- url     : https://prove2.me/theorems/db7e0675-bc06-501e-acc9-502872fc7acf
-- title:
--   Theorem 3.3(i) — $H(50)=246$
-- statement:
--   The minimum diameter of an admissible $50$-tuple is exactly $246$: there is a strictly increasing tuple $h_0<\dots<h_{49}$ with $h_{49}-h_0=246$ missing a residue class modulo every prime, and no admissible $50$-tuple has smaller diameter. The paper proves this by an exhaustive computation in Section 10.
-- source:
--   D.H.J. Polymath 2014, arXiv:1407.4897v4, https://arxiv.org/abs/1407.4897, Theorem 3.3(i)

import Mathlib
import Definitions.hex_21.hex_75.Def_BoundedPrimeGap_definitions

namespace BoundedPrimeGap

theorem H_50 : H 50 = 246 := by
  sorry

end BoundedPrimeGap
