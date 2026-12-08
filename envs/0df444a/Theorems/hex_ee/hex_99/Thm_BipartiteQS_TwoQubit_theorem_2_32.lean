-- Prove2me | Theorems.hex_ee.hex_99.Thm_BipartiteQS_TwoQubit_theorem_2_32
-- name    : BipartiteQS.TwoQubit.theorem_2_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:43.01011+00:00
-- url     : https://prove2.me/theorems/ee99fe3a-3683-5c81-bd8e-5d5ff1d1f886
-- title:
--   Theorem 2.32 (Klemm, Dvir, Clausen and Maier) — $g_{\mu\nu\lambda}=0$ when $\nu_1>|\lambda\cap\mu|$, and some $\nu$ with $\nu_1=|\lambda\cap\mu|$ has $g_{\mu\nu\lambda}\ne0$
-- statement:
--   For all Young diagrams $\mu,\nu,\lambda$ with $k$ boxes and $\nu_1>|\lambda\cap\mu|$, the Kronecker coefficient $g_{\mu\nu\lambda}$ is zero. Conversely, for all Young diagrams $\mu,\lambda$ with $k$ boxes there exists a Young diagram $\nu$ with $k$ boxes and $\nu_1=|\lambda\cap\mu|$ such that $g_{\mu\nu\lambda}\ne0$.
--
--   Differences from the source:
--   - encoding: g_{µνλ} defined by the SU(m) × SU(n) ⊂ SU(mn) multiplicity (2.2) → g_{µνλ} as the multiplicity of V_λ in V_µ ⊗ V_ν (2.8), computed as dim hom_{S_k}(V_µ ⊗ V_ν, V_λ); reason: the thesis proves (2.2) ⇔ (2.8) by (2.3)–(2.8), pp. 36–37, and Theorem 2.32 is a statement about the symmetric-group coefficient
--   - encoding: diagrams µ, ν, λ ⊢ k → frames with k boxes and arbitrary row bounds r₁, r₂, r₃ (zero rows padded); in the converse ν is a frame with at most k rows; reason: every partition of k has at most k rows, and padding with zero rows changes neither the diagram nor the coefficient
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.32, p. 75

import Mathlib
import Definitions.hex_82.hex_d1.Def_BipartiteQS_TwoQubit_Kronecker

set_option autoImplicit false

namespace BipartiteQS.TwoQubit

/-- **Theorem 2.32** (Klemm, Dvir, Clausen and Maier; p. 75). For all Young frames `µ, ν, λ` of
`k` boxes with `ν₁ > |λ ∩ µ|`, the Kronecker coefficient `g_{µνλ}` vanishes. Conversely, for all
`µ, λ ⊢ k` there exists `ν ⊢ k` with `ν₁ = |λ ∩ µ|` and `g_{µνλ} ≠ 0` (every partition of `k`
is a frame with at most `k` rows). -/
theorem theorem_2_32 :
    (∀ (k r₁ r₂ r₃ : ℕ) (mu : Frame k r₁) (nu : Frame k r₂) (la : Frame k r₃),
      interSize la mu < nu.row 0 → BipartiteQS.Semigroup.kron mu nu la = 0) ∧
    (∀ (k r₁ r₃ : ℕ) (mu : Frame k r₁) (la : Frame k r₃),
      ∃ nu : Frame k k, nu.row 0 = interSize la mu ∧ BipartiteQS.Semigroup.kron mu nu la ≠ 0) := by sorry

end BipartiteQS.TwoQubit
