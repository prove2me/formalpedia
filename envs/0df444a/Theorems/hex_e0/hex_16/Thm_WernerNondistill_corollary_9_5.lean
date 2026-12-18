-- Prove2me | Theorems.hex_e0.hex_16.Thm_WernerNondistill_corollary_9_5
-- name    : WernerNondistill.corollary_9_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:31.113058+00:00
-- url     : https://prove2.me/theorems/e016629f-8acc-59f5-b50a-29271234e835
-- title:
--   Corollary 9.5 — for $d>1/\gamma_k$, every $\rho_\alpha$ with $-\gamma_k\le\alpha<-\frac1d$ is NPT and $k$-copy undistillable; the interval is nonempty
-- statement:
--   Let $k\ge2$ and $d>1/\gamma_k$. Then $-\gamma_k<-\frac1d$, and every Werner state $\rho_\alpha^{(d)}$ with $-\gamma_k\le\alpha<-\frac1d$ is NPT and $k$-copy undistillable.
--
--   Differences from the source:
--   - reading: If d > 1/γ_k (k unspecified) → k ≥ 2 bound explicitly; reason: γ_k is defined for k ≥ 2 only (Definition 9.2); d ≥ 2 and α ∈ [−1, 1] follow from d > 1/γ_k ≥ 2 and −1/2 ≤ −γ_k ≤ α < 0
--   - encoding: k-copy distillability: (ρ^Γ)^{⊗k} has a negative expectation on a vector of Schmidt rank at most two → the published WernerTwoCopy.NCopyDistillable (Schmidt rank = rank of the regrouped coefficient matrix, real part of the expectation < 0); reason: the paper's working criterion of Sec. 1; same notion
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Corollary 9.5, p. 18

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Corollary 9.5, p. 18: "(Finite-copy NPT intervals). If `d > 1/γ_k`, then every Werner state
with `−γ_k ≤ α < −1/d` (94) is simultaneously NPT and k-copy undistillable; in particular, this
interval is nonempty."

`k ≥ 2` (γ_k is defined for `k ≥ 2`); `d ≥ 2` and `α ∈ [−1, 1]` follow from the hypotheses.
-/

open Matrix
open scoped ComplexOrder
open WernerTwoCopy

namespace WernerNondistill

/-- **Corollary 9.5.** For `k ≥ 2` and `d > 1/γ_k`, the interval `[−γ_k, −1/d)` is nonempty and every
`ρ^(d)_α` with `α` in it is NPT and not `k`-copy distillable. -/
theorem corollary_9_5 (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd : 1 / gamma k < d) :
    -gamma k < -1 / (d : ℝ) ∧
      ∀ α : ℝ, -gamma k ≤ α → α < -1 / (d : ℝ) →
        ¬ (partialTransposeB (werner d α)).PosSemidef ∧ ¬ NCopyDistillable (werner d α) k := by sorry

end WernerNondistill
