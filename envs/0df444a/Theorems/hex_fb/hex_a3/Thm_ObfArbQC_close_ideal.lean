-- Prove2me | Theorems.hex_fb.hex_a3.Thm_ObfArbQC_close_ideal
-- name    : ObfArbQC.close_ideal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:24.695385+00:00
-- url     : https://prove2.me/theorems/fba3c188-8bc6-5c08-8006-e75a9e14ebab
-- title:
--   Section 4.3: ideal functionalities of diamond-close maps are indistinguishable to polynomial-query distinguishers
-- statement:
--   Let $n,n',r$ be functions of $\lambda$ with $m=r+n'\ge n+2n'$, and let $\Phi_0,\Phi_1:\mathcal D_n\to\mathcal D_{n'}$ be families of quantum maps with $\|\Phi_0-\Phi_1\|_\diamond\le\mathsf{negl}(\lambda)$. Then for every distinguisher $\mathcal D$ making polynomially many forward and inverse queries in any order,
--   $$\Big|\Pr_{W_0\leftarrow\mu^{\mathsf{unif}}_{\Phi_0}}\big[1\leftarrow\mathcal D^{W_0,W_0^\dagger}\big]-\Pr_{W_1\leftarrow\mu^{\mathsf{unif}}_{\Phi_1}}\big[1\leftarrow\mathcal D^{W_1,W_1^\dagger}\big]\Big|=\mathsf{negl}(\lambda),$$
--   where $\mu^{\mathsf{unif}}_{\Phi_b}=\mu^{\mathsf{unif}}_{\Phi_b}(2^m)$.
--
--   This is the step that makes simulation security robust: a circuit implementing $\Phi$ only up to negligible diamond error has an ideal functionality indistinguishable from that of $\Phi$.
--
--   Differences from the source:
--   - generalization: m' = λ + m, and n, n', m the parameters of a polynomial-size circuit with m ≥ n + 2n' → any functions n, n', r of λ with n + n' ≤ r; reason: the argument is independent of the sizes; the paper's case is r = λ + m − n'
--   - reading: polynomial-query distinguisher D (given (1^λ, 1^p)) → computationally unbounded distinguisher family with t(λ) ≤ poly(λ) forward/inverse queries in any order; reason: the paper's query model; the input (1^λ, 1^p) is known to a non-uniform distinguisher
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Section 4.3, proof of Theorem 4.10, p. 35 (PDF 35); announced on p. 10

import Mathlib
import Definitions.hex_4a.hex_81.Def_ObfArbQC_Prelim_Query
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Section 4.3, proof of Theorem 4.10** (arXiv:2601.08969v2, p. 35): ideal functionalities of
diamond-close maps are indistinguishable. If `‖Φ₀ − Φ₁‖_⋄ ≤ negl(λ)`, then every distinguisher making
polynomially many forward and inverse queries has negligible advantage in telling `W₀ ← μ^unif_{Φ₀}`
from `W₁ ← μ^unif_{Φ₁}` (unitaries on `m = r + n'` qubits, `m ≥ n + 2n'`). -/
theorem close_ideal (n n' r : ℕ → ℕ) (h : ∀ lam, n lam + n' lam ≤ r lam)
    (Φ0 Φ1 : (lam : ℕ) → Superop (Bits (n lam)) (Bits (n' lam)))
    (h0 : ∀ lam, IsCPTP (Φ0 lam)) (h1 : ∀ lam, IsCPTP (Φ1 lam))
    (hε : ∃ ν, Negligible ν ∧ ∀ lam, diamondDist (Φ0 lam) (Φ1 lam) ≤ ν lam)
    (t : ℕ → ℕ) (ht : PolyQueries t) (D : (lam : ℕ) → QAdv (Bits (r lam + n' lam)) (t lam)) :
    ∃ ν, Negligible ν ∧ ∀ lam,
      |∫ W : UGrp (Bits (r lam + n' lam)), (D lam).acceptU (W : QOp (r lam + n' lam))
          ∂(muUnif (r lam) (n lam) (n' lam) (Φ0 lam)) -
        ∫ W : UGrp (Bits (r lam + n' lam)), (D lam).acceptU (W : QOp (r lam + n' lam))
          ∂(muUnif (r lam) (n lam) (n' lam) (Φ1 lam))| ≤ ν lam := by sorry

end ObfArbQC
