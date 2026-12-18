-- Prove2me | Theorems.hex_f9.hex_b2.Thm_CoherentQLDPC_theorem_3
-- name    : CoherentQLDPC.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:07.209716+00:00
-- url     : https://prove2.me/theorems/f9b26124-dcde-563c-9ecd-02638e48cfd9
-- title:
--   Theorem 3 — resummation bound $\|\mathrm{Ad}_U-T_{\rm small}\|_\diamond\le\Xi/(1-\Xi)$
-- statement:
--   Let $U$ be a local coherent error with locations $\Lambda$ and interaction graph $H$, let $m\ge1$ and let $T_{\rm small}$ be the sum of the $F_B$ whose $H[B]$-components all have fewer than $m$ locations. Suppose $\|F_\alpha\|_\diamond\le a$ for every $\alpha\in\Lambda$ (with $a\ge0$) and set
--   $$\Xi=\sum_{C\subseteq\Lambda:\ H[C]\text{ connected},\ |C|\ge m}a^{|C|}.$$
--
--   **Theorem 3.** If $\Xi<1$, then
--   $$\big\|\mathrm{Ad}_U-T_{\rm small}\big\|_\diamond\le\frac{\Xi}{1-\Xi}.$$
--
--   This replaces the union bound of stochastic threshold proofs: the norm is controlled by the activity of large clusters only, without a factor exponential in $|\Lambda|$.
--
--   Differences from the source:
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - generalization: m = ⌈d/r⌉ and Γ the check connectivity graph → any integer m ≥ 1 and any graph Γ on the qubits; reason: the proof uses neither d nor the structure of Γ
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
--   - encoding: a real number a with ‖F_α‖_⋄ ≤ a for every α ∈ Λ → additionally 0 ≤ a; reason: a diamond norm is nonnegative, so the hypothesis forces a ≥ 0 whenever Λ ≠ ∅; for Λ = ∅ both sides of (10) are 0
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 3, eqs. (9)–(10), p. 5

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 3 (resummation bound)**, arXiv:2609.20537v1, p. 5. For a local coherent error `U`
with interaction graph `H`, if `‖F_α‖_⋄ ≤ a` for every location `α` and
`Ξ = Σ_{C ⊆ Λ, H[C] connected, |C| ≥ m} a^{|C|} < 1` (9), then
`‖Ad_U − T_small‖_⋄ ≤ Ξ/(1 − Ξ)` (10). -/
theorem theorem_3 {n D r : ℕ} (Γ : SimpleGraph (Fin n)) (c : Circuit n D r) (η : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ α, dnorm (c.F η α) ≤ ENNReal.ofReal a)
    (hXi : c.Xi Γ m a < 1) :
    dnorm (Ad (c.unitary η) - c.Tsmall Γ η m) ≤
      ENNReal.ofReal (c.Xi Γ m a / (1 - c.Xi Γ m a)) := by sorry

end CoherentQLDPC
