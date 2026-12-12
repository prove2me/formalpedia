-- Prove2me | Theorems.hex_f8.hex_4f.Thm_HarmonicFrameUncertainty_finSum_extract_diag
-- name    : HarmonicFrameUncertainty.finSum_extract_diag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:27.571553+00:00
-- url     : https://prove2.me/theorems/f84f07fe-e56c-5dc3-be9a-eab5e1d766cb
-- title:
--   Fin Sum extract diag (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.finSum_extract_diag` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1161-L1203

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.finSum_extract_diag :
    ∀ (n : Nat) (j0 : Fin n) (f : Fin n -> Int),
      finSum n f = f j0 + finSum n (fun i => if i = j0 then 0 else f i) := by sorry
