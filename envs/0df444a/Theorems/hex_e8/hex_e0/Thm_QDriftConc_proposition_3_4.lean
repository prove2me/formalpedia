-- Prove2me | Theorems.hex_e8.hex_e0.Thm_QDriftConc_proposition_3_4
-- name    : QDriftConc.proposition_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:12.290498+00:00
-- url     : https://prove2.me/theorems/e8e047e3-b251-574d-bd88-62ecbfabcff1
-- title:
--   Proposition 3.4 — expected diamond error of a qDRIFT instance $\le t^2\lambda^2/N+Cnt\lambda/N+C\sqrt{nt^2\lambda^2/N}$
-- statement:
--   There is an absolute constant $C>0$ such that for every $n\ge1$, every $n$-qubit Hamiltonian $H=\sum_{j=1}^Lh_j$ (Hermitian terms, $\lambda>0$), every $t>0$ and every $N\ge n$: with $U=e^{-itH}$, $\mathcal U(X)=UXU^\dagger$ and i.i.d. qDRIFT channels $\mathcal V_k(X)=V_kXV_k^\dagger$,
--   $$\mathbb E\Big[\tfrac12\|\mathcal U-\mathcal V_N\circ\cdots\circ\mathcal V_1\|_\diamond\Big]\le\frac{t^2\lambda^2}N+C\frac{nt\lambda}N+C\sqrt{\frac{nt^2\lambda^2}N}.$$
--
--   Differences from the source:
--   - reading: 'C > 0 is a (modest) numerical constant' → ∃ C > 0 quantified before n, the Hamiltonian, t and N; reason: one absolute constant
--   - reading: the trailing '≈ C√(nt²λ²/N)' (large-N approximation) → not stated; reason: an informal approximation, not an inequality
--   - encoding: ‖Φ‖⋄ = max over pure |Ψ⟩ on ℂ^d ⊗ ℂ^d of ‖(Φ ⊗ I)(|Ψ⟩⟨Ψ|)‖₁ (Eq. (18), unnormalized) → published QDriftCompiler.diamondNorm: sup over all X on ℂ^d ⊗ ℂ^d with ‖X‖₁ = 1 of ‖(Φ ⊗ id)(X)‖₁, in ℝ≥0∞; ½‖·‖⋄ is diamondNorm/2; reason: for Hermiticity-preserving maps (every difference of channels used here) the supremum over trace-norm-one inputs is attained at a pure state, so the two agree
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
--   - encoding: max over states/observables, real-valued errors → suprema and expectations of suprema valued in ℝ≥0∞ (true suprema), compared with ENNReal.ofReal of the real bound; reason: avoids the junk value of a real sSup; the bounds are nonnegative so the comparison is the real one
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.4 (p. 20)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.4** (qDRIFT: expected diamond norm error, p. 20). There is an absolute
constant `C > 0` such that for every `n`-qubit Hamiltonian `H = Σ_j h_j` with `λ > 0`, every
`t > 0` and every `N ≥ n`, the i.i.d. qDRIFT channels `𝒱_k(X) = V_kXV_k†` satisfy
`E[½‖𝒰 − 𝒱_N ∘ ⋯ ∘ 𝒱_1‖⋄] ≤ t²λ²/N + C ntλ/N + C √(nt²λ²/N)`, `𝒰(X) = UXU†`,
`U = exp(−itH)`. -/
theorem proposition_3_4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L : ℕ) (h : Fin L → Op (2 ^ n)), (∀ j, (h j).IsHermitian) →
        0 < lam h → ∀ t : ℝ, 0 < t → ∀ N : ℕ, n ≤ N →
          qdriftExpE h N (fun ω => diamondNorm
              (unitaryChannel (hamEvol (hamiltonian h) t) - qdriftChannelProduct h t N ω) / 2) ≤
            ENNReal.ofReal (t ^ 2 * lam h ^ 2 / N + C * n * t * lam h / N +
              C * Real.sqrt (n * t ^ 2 * lam h ^ 2 / N)) := by sorry

end QDriftConc
