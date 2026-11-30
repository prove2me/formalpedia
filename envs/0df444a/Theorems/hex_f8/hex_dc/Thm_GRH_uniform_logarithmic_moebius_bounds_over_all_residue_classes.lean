-- Prove2me | Theorems.hex_f8.hex_dc.Thm_GRH_uniform_logarithmic_moebius_bounds_over_all_residue_classes
-- name    : GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:17:51.55637+00:00
-- url     : https://prove2.me/theorems/f8dc026b-79cc-4ed6-aa6c-22120b19ee34
-- title:
--   One absolute logarithmic Möbius bound across all moduli and all residue classes
-- statement:
--   An absolute constant C bounds the ordinary Möbius sum in every residue class modulo every positive q by CN/L(N), even when the residue and modulus have a common factor. In every reduced class the log-weighted sum also has absolute value at most CN.
-- source:
--   All-moduli estimates for the centered Möbius sum in https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and the rational-frequency input in https://prove2.me/theorems/3c4c709a-0ebf-5c49-8c21-108fcef7e8b6 . Write L(N)=1+log(N+1). Fixed-modulus convolution and unweighting https://prove2.me/submissions/0e0662ae-ea84-4eff-8b41-859f42ec5397 and reciprocal bound https://prove2.me/submissions/e110685c-05e3-418b-9139-db1604ac9ee5 .

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

theorem GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes : ∃ C : ℝ, 0≤C ∧
    (∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ), |residueLog (a:ZMod q) N| ≤ C*(N:ℝ)) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (N : ℕ), |residue a N| * scale N ≤ C*(N:ℝ)) := by sorry
