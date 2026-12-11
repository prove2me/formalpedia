-- Prove2me | Theorems.hex_e2.hex_d3.Thm_HunterOddResolution_n6_n7_n8_bifurcation_sign_change
-- name    : HunterOddResolution.n6_n7_n8_bifurcation_sign_change
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:58.291815+00:00
-- url     : https://prove2.me/theorems/e2d3fd1a-7532-57c0-bcfe-08fd90707736
-- title:
--   N6 n7 n8 bifurcation sign change: 20. Exact (6,1) local-min -> saddle transition across n = 6, 7, 8 at 2k = 4:
-- statement:
--   20. Exact (6,1) local-min -> saddle transition across n = 6, 7, 8 at 2k = 4:
--       At n = 6 (5, 1): delta_u > 0 (evaluated at rational proxy t = 34/10);
--       At n = 7 (6, 1): delta_u = 0 at exact t = 4;
--       At n = 8 (7, 1): at exact rational t = 461/100 (near t* = 4.6114), delta_u < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.n6_n7_n8_bifurcation_sign_change` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L279-L300

theorem HunterOddResolution.n6_n7_n8_bifurcation_sign_change :
    -- For (p, 1) with ratio t = num/den, h0=1, h1=p-t, h2=p(p+1)/2 - p*t + t^2, etc.
    -- At n=7, p=6, t=4: delta_u_num = norm2*(h2 + 2*h1 + 3*h0) - 4*h4 = 0 (already checked!)
    -- At n=8, p=7, t=461/100: check delta_u < 0 via cleared integer evaluation!
    let eval_delta_num (p num den : Int) : Int :=
      let h0 := den^4
      let h1 := (p * den - num) * den^3
      let h2 := (p * (p + 1) / 2 * den^2 - p * den * num + num^2) * den^2
      let h4 := (p * (p + 1) * (p + 2) * (p + 3) / 24 * den^4
                - p * (p + 1) * (p + 2) / 6 * den^3 * num
                + p * (p + 1) / 2 * den^2 * num^2
                - p * den * num^3 + num^4)
      let norm2 := p * den^2 + num^2
      norm2 * (h2 + 2 * h1 + 3 * h0) - 4 * den^2 * h4
    eval_delta_num 5 340 100 > 0 ∧
    eval_delta_num 6 400 100 = 0 ∧
    eval_delta_num 7 461 100 < 0 := by sorry
