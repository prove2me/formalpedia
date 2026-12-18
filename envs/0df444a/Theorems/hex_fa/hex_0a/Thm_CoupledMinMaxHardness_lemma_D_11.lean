-- Prove2me | Theorems.hex_fa.hex_0a.Thm_CoupledMinMaxHardness_lemma_D_11
-- name    : CoupledMinMaxHardness.lemma_D_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:48.430275+00:00
-- url     : https://prove2.me/theorems/fa0a719c-baf0-5fa6-92be-0be4fc4e033b
-- title:
--   Lemma D.11 (corrected: ∥F∥ ≤ √d, η ≤ 1) — the color-0 vertex v₀ approximately minimizes F(v₀)ᵀz over Q^ν(v₀) up to ϵ
-- statement:
--   In the setting of Lemma D.9, assume moreover $\gamma+\sqrt d\,\omega\le\nu$ and $\frac\eta2\omega^2+\sqrt d(1+\eta)\omega+\frac{d\sqrt d\,\omega}{\gamma}\le\epsilon$. Then $F(v_0)^\top v_0\le\min_{z\in Q^\nu(v_0)}F(v_0)^\top z+\epsilon$.
--
--   Differences from the source:
--   - reading: the QuasiVI instance of the construction has 'Lipschitzness constant L > 0' (p. 39) while Problem 8 names G for F and L for A, b → F, A and b are all L-Lipschitz (Promise L L); reason: the proof uses L as the Lipschitz constant of F ('z ↦ Φ_η(z̃, z) is √d(L + η)-Lipschitz', p. 40)
--   - correction: no bound on F beyond Lipschitz continuity (Problem 8) → added premise ∥F(z)∥ ≤ √d for z ∈ [0,1]^d; reason: the proof uses it ('∥F(z)∥ ≤ √d', pp. 37, 40); without it the bound fails for a large multiple of F; excluded: operators with ∥F(z)∥ > √d somewhere on the cube, which the membership reduction removes by rescaling F and ϵ
--   - correction: η > 0 arbitrary in the construction (p. 39) → added premise η ≤ 1; reason: the step Φ_η(z̄ᵢ, v₀) ≤ Φ_η(z₀, v₀) + ℓ (p. 41) needs 4Lµd^{3/2}(1+η)/γ ≤ 8Lµd^{3/2}/γ, i.e. η ≤ 1; Lemma D.12 always takes η ≤ 1; excluded: η > 1
--   - reading: parameters satisfying √d(1 + η)ω + d√dω/γ ≤ ϵ (construction, p. 39) → (η/2)ω² + √d(1 + η)ω + d√dω/γ ≤ ϵ; reason: the proof of Lemma D.11 (p. 42) uses this inequality and Lemma D.12 establishes it; the construction paragraph omits the term (η/2)ω²
--   - encoding: min over Q^ν(z) → sInf of the values over Q^ν(z); reason: the set is nonempty and compact, so the infimum is the minimum
--   - encoding: a panchromatic simplex of the Kuhn triangulation with cubelets of side µ, vertices numbered by color → vertices v = w ∘ σ of a simplex w₀, …, w_d with w_j = µk + µ∑_{l<j} e_{π(l)} in [0,1]^d, for k ∈ ℕ^d, permutations π, σ; reason: the Coxeter-Freudenthal-Kuhn simplices of p. 38 written explicitly
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
-- source:
--   arXiv:2411.03248v3, Lemma D.11, p. 42

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_83.hex_eb.Def_CoupledMinMaxHardness_Sperner

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.11** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.11,
p. 42). "Let v₀ be the vertex of a panchromatic simplex of the HighD-Sperner instance colored with
the color 0. Then, F(v₀)ᵀv₀ ≤ min_{z∈Q^ν(v₀)} F(v₀)ᵀz + ϵ."

**Formalization Note** Setting and premises of Lemma D.9. The parameters satisfy
`γ + √d ω ≤ ν` and `(η/2)ω² + √d(1 + η)ω + d√d ω/γ ≤ ϵ`, the inequality the proof uses (p. 42) and
Lemma D.12 establishes; the construction paragraph (p. 39) omits the term `(η/2)ω²`. `Q^ν(v₀)` is
nonempty and compact, so `sInf` is the minimum. -/
theorem lemma_D_11 {d n : ℕ} (P : QVIFun d n) (L : ℝ) (hP : P.Promise L L)
    (hF : ∀ z ∈ cube d, nrm (P.F z) ≤ Real.sqrt d) (ε ν η μ γ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hγ : 0 < γ) (hineq1 : γ + Real.sqrt d * omegaP d L η μ γ ≤ ν)
    (hineq2 : η / 2 * omegaP d L η μ γ ^ 2 + Real.sqrt d * (1 + η) * omegaP d L η μ γ +
      d * Real.sqrt d * omegaP d L η μ γ / γ ≤ ε)
    (v : Fin (d + 1) → Fin d → ℝ) (hv : IsColoredKuhnSimplex μ v)
    (hpan : IsPanchromatic P γ η v) :
    dot (P.F (v 0)) (v 0) ≤ sInf ((fun w => dot (P.F (v 0)) w) '' P.Q ν (v 0)) + ε := by sorry

end CoupledMinMaxHardness
