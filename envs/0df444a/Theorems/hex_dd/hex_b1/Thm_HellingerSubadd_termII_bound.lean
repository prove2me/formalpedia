-- Prove2me | Theorems.hex_dd.hex_b1.Thm_HellingerSubadd_termII_bound
-- name    : HellingerSubadd.termII_bound
-- status  : Proved
-- author  : @mikedeng1
-- created : 2026-10-30T02:52:33.046785+00:00
-- url     : https://prove2.me/theorems/ddb174a4-0e6d-434b-a4b8-c408e000072a
-- title:
--   Term II: $D^2_{\mathrm H}(\mathbb P_\lambda,\mathbb P)\le 3\lambda\,\mathbb E_{\mathbb P}[\sum_i D^2_{\mathrm H}(P^{(i)},Q^{(i)})]$
-- statement:
--   Let $(\mathcal X_0,\mathcal F_0), (\mathcal X_1,\mathcal F_1), (\mathcal X_2,\mathcal F_2),\dots$ be measurable spaces and let $x_0 \in \mathcal X_0$ be a fixed initial point. For $k \ge 0$ let $P^{(k+1)}(\cdot \mid \cdot)$ and $Q^{(k+1)}(\cdot \mid \cdot)$ be probability kernels from $\mathcal X_0 \times \dots \times \mathcal X_k$ to $\mathcal X_{k+1}$. Write $\mathbb P$ and $\mathbb Q$ for the laws of $(x_0, X_1, \dots, X_n)$ when $X_i \sim P^{(i)}(\cdot \mid x_0, X_{1:i-1})$, respectively $X_i \sim Q^{(i)}(\cdot \mid x_0, X_{1:i-1})$, for $i = 1, \dots, n$. $D^2_{\mathrm H}$ is the squared Hellinger distance $\int(\sqrt{d\mu}-\sqrt{d\nu})^2$ (no factor $1/2$). For $\lambda \in (0, e^{-1})$ let $P^{(i)}_\lambda = (1-\lambda)P^{(i)} + \lambda Q^{(i)}$ and let $\mathbb P_\lambda$ be the law of the process driven by the kernels $P^{(i)}_\lambda$. Assume that $y\mapsto D^2_{\mathrm H}(P^{(k+1)}(\cdot\mid y),Q^{(k+1)}(\cdot\mid y))$ is measurable for every $k<n$. Then
--
--   $$
--   D^2_{\mathrm H}(\mathbb P_\lambda,\mathbb P)\le3\lambda\cdot\mathbb E_{\mathbb P}\Bigl[\sum_{i=1}^nD^2_{\mathrm H}\bigl(P^{(i)}(\cdot\mid X_{1:i-1}),Q^{(i)}(\cdot\mid X_{1:i-1})\bigr)\Bigr].
--   $$
--
--   This is the first bound on the second term of the triangle-inequality split in the proof of Lemma A.13.
--
--   Differences from the source:
--   - generalization: the laws of X_1, …, X_n under X_i ∼ P^(i)(· | X_{1:i−1}), with X^(0) a one-point space → seqLaw κ n x₀ = Kernel.partialTraj κ 0 n x₀ on X 0 × ⋯ × X n, coordinate 0 a fixed initial point x₀ of an arbitrary space X 0; Markov kernels κ k given for every k : ℕ; reason: taking X 0 = PUnit gives the paper's setting; kernels with index ≥ n do not enter seqLaw κ n x₀, and any paper instance extends to all k (e.g. X k = PUnit with the unique kernel beyond n)
--   - encoding: P^(i)(· | x_{1:i−1}) for i = 1, …, n → κ (i − 1) applied to frestrictLe₂ of the trajectory (coordinates 0, …, i − 1); sum over k : Fin n; reason: 0-based indexing of Lean's ℕ-indexed Ionescu-Tulcea construction; the same kernels and the same sum
--   - encoding: E[Σ D²_H(P^(i), Q^(i))] with no measurability statement → ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y)); reason: the paper's expectation presupposes a measurable integrand; the hypothesis only excludes cases where that expectation is undefined (on general measurable spaces it is not automatic)
--   - encoding: real-valued divergences and expectations, real constants → values in ℝ≥0∞, expectations as lintegral, constants via ENNReal.ofReal; reason: every quantity is non-negative and finite where the paper uses it; the same instances
-- source:
--   Foster, Kakade, Qian & Rakhlin, The Statistical Complexity of Interactive Decision Making, arXiv:2112.13487v3, proof of Lemma A.13, p. 74 (Term II, display after "Altogether we have")

import Mathlib
import Definitions.hex_b5.hex_fe.Def_HellingerSubadd_hellingerSq
import Definitions.hex_a7.hex_e3.Def_HellingerSubadd_seqLaw
import Definitions.hex_f0.hex_41.Def_HellingerSubadd_condHellingerSum
import Definitions.hex_9e.hex_0f.Def_HellingerSubadd_mixKernel

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace HellingerSubadd

/-- **Term II bound: `D²_H(P_λ, P) ≤ 3λ · E_P[Σ D²_H(P^(i), Q^(i))]`.**
Foster, Kakade, Qian & Rakhlin, *The Statistical Complexity of Interactive Decision Making*,
arXiv:2112.13487v3, proof of Lemma A.13, p. 74 (display after "Altogether we have"):
"D²_H(P_λ, P) ≤ 3λ · E_P[Σ_{i=1}^n D²_H(P^(i)(· | X_{1:i−1}), Q^(i)(· | X_{1:i−1}))]".

Here `κ` are the kernels `P^(i)`, `η` the kernels `Q^(i)`, `P_λ = seqLaw (mixKernel κ η lam) n x₀`,
`P = seqLaw κ n x₀`, and `λ ∈ (0, e⁻¹)` is the proof's parameter (p. 73).

**Formalization Note.** The conditional squared Hellinger distances `y ↦ D²_H(κ k y, η k y)` are
assumed measurable for `k < n`; the paper's expectation presupposes it. Sequential laws as in
`seqLaw` (coordinate 0 a common initial point). Values in `ℝ≥0∞`, the real factor through
`ENNReal.ofReal`. -/
theorem termII_bound {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ η : (k : ℕ) → Kernel (Π i : Iic k, X i) (X (k + 1)))
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)]
    (x₀ : Π i : Iic 0, X i) (n : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < Real.exp (-1))
    (hmeas : ∀ k < n, Measurable (fun y => hellingerSq (κ k y) (η k y))) :
    hellingerSq (seqLaw (mixKernel κ η lam) n x₀) (seqLaw κ n x₀)
      ≤ ENNReal.ofReal (3 * lam) * ∫⁻ x, condHellingerSum κ η n x ∂(seqLaw κ n x₀) := by sorry

end HellingerSubadd
