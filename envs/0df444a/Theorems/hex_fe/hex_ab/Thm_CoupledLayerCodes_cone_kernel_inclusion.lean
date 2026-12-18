-- Prove2me | Theorems.hex_fe.hex_ab.Thm_CoupledLayerCodes_cone_kernel_inclusion
-- name    : CoupledLayerCodes.cone_kernel_inclusion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:01.322622+00:00
-- url     : https://prove2.me/theorems/feab3213-eb99-5f22-a32d-1f1ac434f3e2
-- title:
--   Inclusion $\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\subseteq\mathrm{Ker}\,d^T$ and cancellation of the ancillas
-- statement:
--   Let $(\epsilon_x,\epsilon'_x,d')$ be an X-type mapping cone (Fig. 5) on a CSS code $A\to Q\xrightarrow{d^T}B$, i.e. $d^T\epsilon_x=d'^T\epsilon'_x$. Then for every $\mu\in\mathrm{Ker}\,\epsilon'_x$: $\epsilon_x(\mu)\in\mathrm{Ker}\,d^T$, and
--   $$\prod_{e_x\in\mu}e_x=\prod_{q\in\epsilon_x(\mu)}X_q\prod_{q_x\in\epsilon'_x(\mu)}X_{q_x}=\prod_{q\in\epsilon_x(\mu)}X_q,$$
--   so the X on the ancilla qubits cancel and the cone gauges the X-symmetry $\epsilon_x(\mathrm{Ker}\,\epsilon'_x)$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "we can think of Q_x as the gauge qubits introduced in order to gauge a subset of the X-symmetry" → not formalized beyond the two displayed facts; reason: an interpretation; its mathematical content is the inclusion and the product identity
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Inclusion ϵx(Ker ϵ′x) ⊆ Ker dT (Sec. II C), p. 5

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **Inclusion `ε_x(Ker ε'_x) ⊆ Ker dᵀ`** (arXiv:2608.10069v1, Sec. II C, p. 5).
For an X-type mapping cone (Fig. 5, `dᵀ ε_x = d'ᵀ ε'_x`) on a CSS code: for every
`μ ∈ Ker ε'_x`, `ε_x(μ) ∈ Ker dᵀ`, and `∏_{e_x ∈ μ} e_x = ∏_{q ∈ ε_x(μ)} X_q` (the X on the ancillas
`Q_x` cancel), so the cone gauges the X-symmetry `ε_x(Ker ε'_x)`. -/
theorem cone_kernel_inclusion {A Q B E Qx : Type*} (C : CSSCode A Q B) (K : XCone Q B E Qx)
    (hK : K.IsValid C) :
    (∀ μ ∈ LinearMap.ker (lin K.ε'), lin K.ε μ ∈ perp C.d) ∧
    ∀ μ ∈ LinearMap.ker (lin K.ε'),
      μ.sum (fun e a => a • coneXStab K e) = relabel Sum.inl (Xop (lin K.ε μ)) := by sorry

end CoupledLayerCodes
