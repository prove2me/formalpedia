-- Prove2me | Theorems.hex_fe.hex_e2.Thm_QDriftConc_theorem_1
-- name    : QDriftConc.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:26.563713+00:00
-- url     : https://prove2.me/theorems/fee2c77e-a6dd-5c26-b7f9-ede2bd831d93
-- title:
--   Theorem 1 — qDRIFT gate complexity for small diamond distance: $N\ge C(n+\log(1/\delta))t^2\lambda^2/\epsilon^2$
-- statement:
--   There is an absolute constant $C>0$ such that for every $n\ge1$, every $n$-qubit Hamiltonian $H=\sum_{j=1}^Lh_j$ with Hermitian terms and $\lambda=\sum_j\|h_j\|>0$, every $t>0$, $\epsilon>0$, $\delta\in(0,1)$, and every gate count
--   $$N\ge C\,(n+\log(1/\delta))\,t^2\lambda^2/\epsilon^2,$$
--   the qDRIFT product formula $V_N\cdots V_1$ (Eq. (4)) satisfies, with probability at least $1-\delta$ over the $N$ i.i.d. draws,
--   $$\max_{|\psi\rangle}\max_{\|O\|\le1}\big|\langle O\rangle_{V_N\cdots V_1|\psi\rangle}-\langle O\rangle_{e^{-itH}|\psi\rangle}\big|<\epsilon ,$$
--   where $\langle O\rangle_{|\phi\rangle}=\langle\phi|O|\phi\rangle$, $|\psi\rangle$ ranges over unit vectors and $O$ over all operators with $\|O\|\le1$.
--
--   Differences from the source:
--   - reading: N ≥ Ω((n + log(1/δ))t²λ²/ϵ²) → ∃ C > 0 (before n, H, t, ϵ, δ, N) with N ≥ C(n + log(1/δ))t²λ²/ϵ²; reason: Ω(·) hides one absolute constant
--   - generalization: ϵ ∈ (0, 1) (the proof's range at (25)) → every ϵ > 0; reason: for large ϵ the claim follows from the ϵ ≤ 4tλ case or holds surely (error ≤ 4tλ)
--   - reading: δ unconstrained → δ ∈ (0, 1); reason: a failure probability; log(1/δ) must be finite and nonnegative
--   - encoding: max over states/observables, real-valued errors → suprema and expectations of suprema valued in ℝ≥0∞ (true suprema), compared with ENNReal.ofReal of the real bound; reason: avoids the junk value of a real sSup; the bounds are nonnegative so the comparison is the real one
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Theorem 1 (p. 4)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Theorem 1** (qDRIFT: gate complexity for small diamond distance, p. 4). There is an
absolute constant `C > 0` such that for every `n`-qubit Hamiltonian `H = Σ_j h_j` with
`λ = Σ_j ‖h_j‖ > 0`, every `t > 0`, `ϵ > 0` and `δ ∈ (0,1)`, and every gate count
`N ≥ C (n + log(1/δ)) t²λ²/ϵ²`, the qDRIFT product formula `V_N ⋯ V_1` (Eq. (4)) satisfies,
with probability at least `1 − δ`,
`max_{|ψ⟩} max_{‖O‖ ≤ 1} |⟨O⟩_{V_N⋯V_1|ψ⟩} − ⟨O⟩_{exp(−itH)|ψ⟩}| < ϵ`. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L : ℕ) (h : Fin L → Op (2 ^ n)), (∀ j, (h j).IsHermitian) →
        0 < lam h → ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ N : ℕ, C * (n + Real.log (1 / δ)) * t ^ 2 * lam h ^ 2 / ε ^ 2 ≤ N →
          1 - δ ≤ qdriftProb h N {ω | worstErr (qdriftProduct h t N ω)
              (hamEvol (hamiltonian h) t) < ENNReal.ofReal ε} := by sorry

end QDriftConc
