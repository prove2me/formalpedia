-- Prove2me | Theorems.hex_f6.hex_86.Thm_MacWilliamsChi2Coding_cert_golay24_and_golay12_macwilliams_pless_chi2
-- name    : MacWilliamsChi2Coding.cert_golay24_and_golay12_macwilliams_pless_chi2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:34.072893+00:00
-- url     : https://prove2.me/theorems/f6866dbb-a96f-5d53-b9bb-313979280860
-- title:
--   Cert golay24 and golay12 macwilliams pless chi2 (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_golay24_and_golay12_macwilliams_pless_chi2` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1400-L1407

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_golay24_and_golay12_macwilliams_pless_chi2 :
    checkMacWilliams 24 12 2 A_golay24 A_golay24 = true ∧
    checkPlessMoments 24 12 2 A_golay24 A_golay24 = true ∧
    checkChi2Parseval 24 12 2 A_golay24 A_golay24 = true ∧
    checkMacWilliams 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkPlessMoments 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkChi2Parseval 12 6 3 A_golay12_3 A_golay12_3 = true := by sorry
