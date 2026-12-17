-- Prove2me | Theorems.hex_f1.hex_0a.Thm_WernerNondistill_eta_asymptotics
-- name    : WernerNondistill.eta_asymptotics
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:08.048037+00:00
-- url     : https://prove2.me/theorems/f10a1e39-78b7-52bf-aac2-27dd8cb1b38b
-- title:
--   Sec. 9 (end of the proof of Corollary 9.4) — $k\eta_k\to\mathrm{arsinh}(\frac12)$
-- statement:
--   The earlier constants also satisfy $k\eta_k\to c_0=\mathrm{arsinh}(\frac12)$ ($=\log\frac{1+\sqrt5}2$) as $k\to\infty$.
--
--   Differences from the source:
--   - encoding: k η_k → c0 → Tendsto of k ↦ k η_k over ℕ to arsinh(1/2); reason: Lean convention; c0 = arsinh(1/2) as defined in the proof
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 9, k·η_k → log φ (end of proof of Cor. 9.4), p. 18

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, End of the proof of Corollary 9.4, p. 18 (`c0 = arsinh(1/2)`): "The same calculation applied to
`r_k(c/k) = 1 − 2S_k(c)` shows that the earlier constants also satisfy `k η_k → c0`; the gain in
Equation (87) is a finite-k sharpening."
-/

open Matrix
open Filter Topology

namespace WernerNondistill

/-- **`k η_k → arsinh(1/2)`** (end of the proof of Corollary 9.4). -/
theorem eta_asymptotics :
    Tendsto (fun k : ℕ => (k : ℝ) * eta k) atTop (𝓝 (Real.arsinh (1 / 2))) := by sorry

end WernerNondistill
