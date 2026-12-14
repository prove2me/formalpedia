-- Prove2me | Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined
-- name    : WernerNondistill.gamma_well_defined
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:29.681744+00:00
-- url     : https://prove2.me/theorems/e3f98b20-3e7c-5319-9d29-3ebe49d226e3
-- title:
--   Sec. 9 (after Definition 9.2) — $p_k$ has exactly one zero in $(0,\frac12]$, so $\gamma_k$ is well defined
-- statement:
--   For every $k\ge2$ the polynomial $p_k$ of (85)–(86) has exactly one zero in $(0,\frac12]$; it is $\gamma_k$.
--
--   Differences from the source:
--   - encoding: Definition 9.2: γ_k is the unique zero → adds the conjunct that the Lean γ_k (supremum of the zero set) lies in (0, 1/2] and is a zero of p_k; reason: ties the Lean definition to Definition 9.2; it follows from the uniqueness clause
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 9, well-definedness of γ_k (after Def. 9.2), p. 17

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 9, after Definition 9.2, p. 17: "The zero is well-defined. … Moreover, `p_k(0) = 1`,
`p_2(1/2) = 0`, and `p_k(1/2) < 0` for `k ≥ 3` … Thus there is exactly one zero in `(0, 1/2]`."
-/

open Matrix

namespace WernerNondistill

/-- **Well-definedness of `γ_k`** (p. 17). For every `k ≥ 2`, `p_k` has exactly one zero in
`(0, 1/2]`, and `γ_k` is that zero. -/
theorem gamma_well_defined (k : ℕ) (hk : 2 ≤ k) :
    (∃! a : ℝ, a ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k a = 0) ∧
      gamma k ∈ Set.Ioc 0 (1 / 2) ∧ pPoly k (gamma k) = 0 := by sorry

end WernerNondistill
