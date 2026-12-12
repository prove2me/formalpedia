-- Prove2me | Theorems.hex_de.hex_10.Thm_HarmonicFrameUncertainty_welch_coherence_defect_floor
-- name    : HarmonicFrameUncertainty.welch_coherence_defect_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:37:28.449042+00:00
-- url     : https://prove2.me/theorems/de109397-1b61-5f6b-8235-9b574f979216
-- title:
--   Welch coherence defect floor: **Theorem 14 (Defect-Sharpened Welch Coherence Floor, Theorem 4.1(a) Eq. (8)).**
-- statement:
--   **Theorem 14 (Defect-Sharpened Welch Coherence Floor, Theorem 4.1(a) Eq. (8)).**
--   If a unit-norm frame has `M > d >= 1`, cleared frame potential `d * F = M^2 + d * deltaTF`,
--   and off-diagonal squared coherence ceiling `M*(M-1)*mu2 >= F - M`, then
--     `d * M * (M - 1) * mu2 >= M * (M - d) + d * deltaTF`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.welch_coherence_defect_floor` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L975-L988

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.welch_coherence_defect_floor (d M F deltaTF mu2 : Int)
    (hd : 0 ≤ d)
    (hF : d * F = M * M + d * deltaTF)
    (hmu : F - M ≤ M * (M - 1) * mu2) :
    M * (M - d) + d * deltaTF ≤ d * (M * (M - 1) * mu2) := by sorry
