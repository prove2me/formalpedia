-- Prove2me | Theorems.hex_ff.hex_a1.Thm_RechtReSharp_cheb_double_coupled
-- name    : RechtReSharp.cheb_double_coupled
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:38:06.597718+00:00
-- url     : https://prove2.me/theorems/ffa1cfd7-3fe9-5d54-a95a-7f147a29c3cd
-- title:
--   Cheb double coupled: Universal double-angle identities for T_{2r} and T_{2r+1}
-- statement:
--   Universal double-angle identities for T_{2r} and T_{2r+1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReSharp.cheb_double_coupled` from `src/lean/RechtReSharpThreshold.lean` (`ARR-2026-00KMYD0W1K9MWAVD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sharp Boolean-Harmonic Threshold n >= csc^2(pi/(2m)), Chebyshev Measure Rigidity, and Neumann-Laplacian Poincare Bounds for the Noncommutative AM--GM Inequa", AIRR.SCIENCE record ARR-2026-00KMYD0W1K9MWAVD, https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/ — src/lean/RechtReSharpThreshold.lean#L104-L125

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem RechtReSharp.cheb_double_coupled (r : Nat) (x : Int) :
    chebT (2 * r) x = 2 * chebT r x * chebT r x - 1 ∧
    chebT (2 * r + 1) x = 2 * chebT (r + 1) x * chebT r x - x := by sorry
