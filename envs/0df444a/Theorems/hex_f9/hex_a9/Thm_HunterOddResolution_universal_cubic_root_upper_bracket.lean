-- Prove2me | Theorems.hex_f9.hex_a9.Thm_HunterOddResolution_universal_cubic_root_upper_bracket
-- name    : HunterOddResolution.universal_cubic_root_upper_bracket
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:34.830459+00:00
-- url     : https://prove2.me/theorems/f9a92afe-ba32-50b3-94a8-26f2d1ddd446
-- title:
--   Universal cubic root upper bracket: 6. Universal degree-4 odd-n cubic root bracket:
-- statement:
--   6. Universal degree-4 odd-n cubic root bracket:
--       At s = 0, P_{r,2}(1) = -6 < 0; at s = 1/r, cleared of r^3 > 0:
--       r(r+1) + 3r(r+1) + 6r^3 > 6r^3, proving 0 < s_* < 1/r (i.e. 1 < t_* < (r+1)/r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.universal_cubic_root_upper_bracket` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L72-L79

theorem HunterOddResolution.universal_cubic_root_upper_bracket (r : Nat) (hr : 1 ≤ r) :
    6 * r * r * r < r * (r + 1) + 3 * r * (r + 1) + 6 * r * r * r := by sorry
