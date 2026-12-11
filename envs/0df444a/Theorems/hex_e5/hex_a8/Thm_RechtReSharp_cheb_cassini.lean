-- Prove2me | Theorems.hex_e5.hex_a8.Thm_RechtReSharp_cheb_cassini
-- name    : RechtReSharp.cheb_cassini
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:35:49.740659+00:00
-- url     : https://prove2.me/theorems/e5a888f9-8e5e-5c24-a4b2-d170b61a7784
-- title:
--   Cheb cassini: Universal Cassini identity: T_{r+1}(x)^2 + T_r(x)^2 - 2 x T_{r+1}(x) T_r(x) = 1 - x^2
-- statement:
--   Universal Cassini identity: T_{r+1}(x)^2 + T_r(x)^2 - 2 x T_{r+1}(x) T_r(x) = 1 - x^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReSharp.cheb_cassini` from `src/lean/RechtReSharpThreshold.lean` (`ARR-2026-00KMYD0W1K9MWAVD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequa", AIRR.SCIENCE record ARR-2026-00KMYD0W1K9MWAVD, https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/ — src/lean/RechtReSharpThreshold.lean#L94-L102

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem RechtReSharp.cheb_cassini (r : Nat) (x : Int) :
    chebT (r + 1) x * chebT (r + 1) x + chebT r x * chebT r x
      - 2 * x * chebT (r + 1) x * chebT r x = 1 - x * x := by sorry
