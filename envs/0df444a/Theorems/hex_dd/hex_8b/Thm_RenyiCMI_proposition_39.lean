-- Prove2me | Theorems.hex_dd.hex_8b.Thm_RenyiCMI_proposition_39
-- name    : RenyiCMI.proposition_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:12.218947+00:00
-- url     : https://prove2.me/theorems/dd8bc102-ad16-5c53-86ce-ceb3f2fdb081
-- title:
--   Proposition 39: $I''_\alpha,\ \tilde I''_\alpha\le2\min\{\log d_A,\log d_B\}$
-- statement:
--   For every state $\rho_{ABC}$: $I''_\alpha(A;B|C)_\rho\le2\min\{\log d_A,\log d_B\}$ for $\alpha\in[0,1)\cup(1,2]$ (F.3), and $\tilde I''_\alpha(A;B|C)_\rho\le2\min\{\log d_A,\log d_B\}$ for $\alpha\in(1/2,1)\cup(1,\infty)$ (F.4), where $I''_\alpha=\inf_{\sigma_{ABC}}\Delta_\alpha(\rho,\sigma_{AC},\sigma_C,\sigma_{BC})$ and $\tilde I''_\alpha$ likewise with $\tilde\Delta_\alpha$, over $\sigma_{ABC}$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$.
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 39, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Proposition 39** (arXiv:1403.6102v6, p. 46, Eqs. (F.3)-(F.4)). For every state `ρ_ABC`:
`I''_α(A;B|C)_ρ ≤ 2 min{log d_A, log d_B}` for `α ∈ [0,1) ∪ (1,2]`, and
`Ĩ''_α(A;B|C)_ρ ≤ 2 min{log d_A, log d_B}` for `α ∈ (1/2,1) ∪ (1,∞)`. -/
theorem proposition_39 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ α ∈ Set.Ico (0 : ℝ) 1 ∪ Set.Ioc 1 2, renyiCMIpp ρ α ≤ (((2 * min (Real.log (Fintype.card A)) (Real.log (Fintype.card B)) : ℝ)) : EReal)) ∧
    (∀ α ∈ Set.Ioo (1 / 2 : ℝ) 1 ∪ Set.Ioi 1, sandwichedRenyiCMIpp ρ α ≤ (((2 * min (Real.log (Fintype.card A)) (Real.log (Fintype.card B)) : ℝ)) : EReal)) := by sorry

end RenyiCMI
