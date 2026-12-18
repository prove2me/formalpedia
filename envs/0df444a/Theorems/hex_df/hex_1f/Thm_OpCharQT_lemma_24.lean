-- Prove2me | Theorems.hex_df.hex_1f.Thm_OpCharQT_lemma_24
-- name    : OpCharQT.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:14.151489+00:00
-- url     : https://prove2.me/theorems/df1fbf63-d422-572b-a3d8-a279f97b8ddc
-- title:
--   Lemma 24: qudit equiprobability, $p(\vec\mu|\vec\zeta)=(1/d^2)^{\mathrm{len}\,\vec\zeta}$
-- statement:
--   Fix $d\ge1$ and unitaries $\xi_1,\xi_2$ on $\mathbb C^d$. Consider an instance of the qudit group generator experiment in which Alice's and Bob's settings $s\in\mathbb Z_d^2\setminus\{(0,0)\}$ are $d$-outcome measurements with complex outcome weights (expectations by Eq. (20)), Erwin's effects $\phi^{(r)}_\mu$, $\mu\in\mathbb Z_d^2$, form measurements, and the qudit Condition 1 holds: the loop correlations reproduce $p(\vec\mu|\vec\zeta)\,K^L_{\vartheta(\vec m_1)}C^{(r)}_\mu K^R_{\vartheta(\vec m_2)}$, with $C^{(r)}_\mu$ the correlation matrices of the qudit realization and $K^L,K^R$ the correction matrices of the qudit teleportation protocol. Then for every zero-padded setting $\vec\zeta$ and every $\vec\mu\in(\mathbb Z_d^2)^{\mathrm{len}\,\vec\zeta}$,
--   $$p(\vec\mu|\vec\zeta)=\Big(\frac1{d^2}\Big)^{\mathrm{len}\,\vec\zeta}.$$
--
--   This is the qudit analogue of Lemma 5; it allows the results of Sec. III D to be re-derived for qudits.
--
--   Differences from the source:
--   - reading: the qudit hierarchy "structurally identical to the qubit case" (Condition 1 not written out) → Condition 1 with target K^L_{ϑ(m₁)} C^(r)_µ K^R_{ϑ(m₂)}, C^(r)_µ = d²⟨w_s ⊗ Π_{r,µ} ⊗ w_t⟩, K^L = diag(ω^{pq′+qp′}), K^R = diag(ω^{pq′−qp′}), ϑ the sum in ℤ_d²; reason: these are the correction matrices the qudit realization produces (numerical check, d = 3, up to three Erwins, random ξ₁, ξ₂); for d = 2 both are the qubit K_µ
--   - reading: Condition 1 (correlation matrices conditioned on the outcomes) → Condition 1 in the unconditional form Eq. (8), Λ^(ζ)_µ ρ̂(A_ν)(B_α) = p(µ|ζ)(C^(ζ)_µ)_να; reason: the conditioned correlation is undefined when p(µ|ζ) = 0; Eq. (8) is the form all proofs use
--   - generalization: ξ₁, ξ₂ generating the symmetry group of the qudit state space → arbitrary unitaries ξ₁, ξ₂; reason: the conclusion uses only the regularity of the correction matrices and the unit row and column of C^(r)_µ
--   - generalization: Alice's and Bob's weights are the eigenvalues of w_s on its eigenbasis PVM, and the GPT axioms hold → arbitrary effects, arbitrary complex weights, no GPT axioms; reason: the proof does not use them
--   - generalization: d ≥ 2 (Sec. VI C 1) → every d ≥ 1; reason: for d = 1 the claim holds trivially; the paper's range is a special case
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Lemma 24, p. 15

import Mathlib
import Definitions.hex_0f.hex_8e.Def_OpCharQT_Qudit

set_option autoImplicit false

namespace OpCharQT

/-- Lemma 24 (arXiv:2610.03694v2, p. 15). In the qudit setting (`ℤ_d²`-valued outcomes for
Erwin, Weyl observables measured through `d`-outcome measurements with complex weights,
Eq. (20)), if Erwin's effects form measurements and the qudit Condition 1 holds (target
`K^L_{ϑ(m₁)} C⁽ʳ⁾_μ K^R_{ϑ(m₂)}`, `C⁽ʳ⁾_μ` the correlation matrices of the qudit realization with
arbitrary unitaries `ξ₁, ξ₂`), then `p(μ⃗|ζ) = (1/d²)^{len ζ}`. -/
theorem lemma_24 (d : ℕ) [NeZero d] {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ξ₁ ξ₂ : Matrix.unitaryGroup (ZMod d) ℂ) (I : QInstance d VA W) (hmeas : I.MeasCond)
    (hC : I.Condition1 (ξ₁ : Matrix (ZMod d) (ZMod d) ℂ) (ξ₂ : Matrix (ZMod d) (ZMod d) ℂ))
    (m₁ : List (Qd d)) (r : Fin 3) (μ : Qd d) (m₂ : List (Qd d)) :
    I.prob (QInstance.zp m₁ r μ m₂) = (1 / (d : ℝ) ^ 2) ^ (QInstance.zp m₁ r μ m₂).length := by sorry

end OpCharQT
