-- Prove2me | Theorems.hex_df.hex_aa.Thm_NeutronDiffQ_lemma_11
-- name    : NeutronDiffQ.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:51.235088+00:00
-- url     : https://prove2.me/theorems/dfaa2b54-c2be-5d85-93d5-f8c1b273af72
-- title:
--   Lemma 11 — $\mathrm{swap}_{r,c}Q^\dagger P$ is a $(\sqrt{r_{\max}c_{\max}},q+b+2,0)$-block encoding of $A'$
-- statement:
--   Let $A\in\mathbb C^{N_r\times N_c}$, $A_{jk}=e^{i\phi_{jk}}|A_{jk}|$, be nonzero with $\max(N_r,N_c)\le m=2^b$, and let $A'$ be its $m\times m$ top-left embedding (0-indexed). Let $r,c$ be $b$-qubit registers, $r_{\rm slack},c_{\rm slack}$ one-qubit registers and $\mathrm{anc}$ a $q$-qubit register. Let $c_k=\sum_j|A_{jk}|$, $r_j=\sum_k|A_{jk}|$, $c_{\max}=\max_kc_k$, $r_{\max}=\max_jr_j$. Suppose the unitary column oracle $P$ acts as
--   $$P:|0\rangle_r|0\rangle_{r_{\rm slack}}|k\rangle_c|0\rangle_{\rm anc}\mapsto\Big(\sum_{j=0}^{N_r-1}e^{i\phi_{jk}}\sqrt{\tfrac{|A_{jk}|}{c_{\max}}}|j\rangle_r|0\rangle_{r_{\rm slack}}+\sqrt{1-\tfrac{c_k}{c_{\max}}}|0\rangle_r|1\rangle_{r_{\rm slack}}\Big)|k\rangle_c|0\rangle_{\rm anc}$$
--   for $k<N_c$ and $P:|0\rangle_r|0\rangle_{r_{\rm slack}}|k\rangle_c|0\rangle_{\rm anc}\mapsto|0\rangle_r|0\rangle_{r_{\rm slack}}|k\rangle_c|1\rangle_{\rm anc}$ otherwise, and the unitary row oracle $Q$ acts as
--   $$Q:|0\rangle_c|0\rangle_{c_{\rm slack}}|j\rangle_r|0\rangle_{\rm anc}\mapsto\Big(\sum_{k=0}^{N_c-1}\sqrt{\tfrac{|A_{jk}|}{r_{\max}}}|k\rangle_c|0\rangle_{c_{\rm slack}}+\sqrt{1-\tfrac{r_j}{r_{\max}}}|0\rangle_c|1\rangle_{c_{\rm slack}}\Big)|j\rangle_r|0\rangle_{\rm anc}$$
--   for $j<N_r$ and $Q:|0\rangle_c|0\rangle_{c_{\rm slack}}|j\rangle_r|0\rangle_{\rm anc}\mapsto|0\rangle_c|0\rangle_{c_{\rm slack}}|j\rangle_r|1\rangle_{\rm anc}$ otherwise. Then
--   $$\mathrm{swap}_{r,c}\,Q^\dagger P\ \text{ is a }\ \big(\sqrt{r_{\max}c_{\max}},\,q+b+2,\,0\big)\text{-block encoding of }A',$$
--   the ancillas being $r,r_{\rm slack},c_{\rm slack},\mathrm{anc}$ in the zero state and the system register $c$.
--
--   This row/column-oracle construction gives the subnormalization $\sqrt2$ for the interpolation operator, matching Lemma 8.
--
--   Differences from the source:
--   - generalization: the ancilla state |1⟩_anc in (96) and (98) → any fixed ancilla basis state a₁ ≠ 0; reason: a₁ = 1 (the integer 1, which needs q ≥ 1) is the paper's case
--   - encoding: A arbitrary → A ≠ 0; reason: for A = 0, c_max = r_max = 0 and the amplitudes |A_jk|/c_max in (95) and (97) are undefined; the hypothesis excludes only this undefined case
--   - encoding: the phases e^{iϕ_jk} with A_jk = e^{iϕ_jk}|A_jk| → e^{i arg A_jk}; reason: any admissible phase gives the same amplitude e^{iϕ_jk}√(|A_jk|/c_max), and arg is one such phase
--   - encoding: (q + b + 2)-qubit ancilla in the first tensor factor (Definition 1) → ancilla registers (r, rslack, cslack, anc), a (b + 2 + q)-qubit register, paired with the system register c; reason: the paper's register roles; any fixed identification of these registers with q + b + 2 qubits gives the same block
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 11, p. 23

import Mathlib
import Definitions.hex_c2.hex_8e.Def_NeutronDiffQ_BlockEnc

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 11** (arXiv:2604.05098v2, p. 23; restating [44, Lemma 47]). Let `A ∈ ℂ^{N_r × N_c}` be
nonzero with `max(N_r, N_c) ≤ m = 2^b`, and `A'` its `m × m` top-left embedding. Let `P` (the
column oracle, on registers `r, rslack, c, anc`) and `Q` (the row oracle, on `c, cslack, r, anc`)
be unitaries acting on the listed inputs as in (95)-(98), with `|1⟩_anc` any fixed ancilla basis
state `a₁ ≠ 0`. Then `swap_{r,c} Q† P` is a `(√(r_max c_max), q + b + 2, 0)`-block encoding of
`A'`, the ancillas being `r, rslack, cslack, anc` (in `|0⟩`) and the system register `c`. -/
theorem lemma_11 {Nr Nc b q : ℕ} (A : Matrix (Fin Nr) (Fin Nc) ℂ) (hA : A ≠ 0)
    (hNr : Nr ≤ 2 ^ b) (hNc : Nc ≤ 2 ^ b) (a₁ : Fin (2 ^ q)) (ha₁ : a₁ ≠ 0)
    (P : Matrix (RegP b q) (RegP b q) ℂ) (hP : P ∈ Matrix.unitaryGroup (RegP b q) ℂ)
    (Q : Matrix (RegQ b q) (RegQ b q) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (RegQ b q) ℂ)
    -- (95): `P|0⟩_r|0⟩_rslack|k⟩_c|0⟩_anc` for `k < N_c`
    (hP95 : ∀ k : Fin Nc,
      P *ᵥ Pi.single (0, 0, Fin.castLE hNc k, 0) 1 =
        (∑ j : Fin Nr, (Complex.exp (Complex.I * Complex.arg (A j k)) *
            (Real.sqrt (‖A j k‖ / cmax A) : ℂ)) • Pi.single (Fin.castLE hNr j, 0, Fin.castLE hNc k, 0) 1) +
          (Real.sqrt (1 - colSum A k / cmax A) : ℂ) • Pi.single (0, 1, Fin.castLE hNc k, 0) 1)
    -- (96): otherwise
    (hP96 : ∀ k : Fin (2 ^ b), Nc ≤ (k : ℕ) →
      P *ᵥ Pi.single (0, 0, k, 0) 1 = Pi.single (0, 0, k, a₁) 1)
    -- (97): `Q|0⟩_c|0⟩_cslack|j⟩_r|0⟩_anc` for `j < N_r`
    (hQ97 : ∀ j : Fin Nr,
      Q *ᵥ Pi.single (0, 0, Fin.castLE hNr j, 0) 1 =
        (∑ k : Fin Nc, (Real.sqrt (‖A j k‖ / rmax A) : ℂ) •
            Pi.single (Fin.castLE hNc k, 0, Fin.castLE hNr j, 0) 1) +
          (Real.sqrt (1 - rowSum A j / rmax A) : ℂ) • Pi.single (0, 1, Fin.castLE hNr j, 0) 1)
    -- (98): otherwise
    (hQ98 : ∀ j : Fin (2 ^ b), Nr ≤ (j : ℕ) →
      Q *ᵥ Pi.single (0, 0, j, 0) 1 = Pi.single (0, 0, j, a₁) 1) :
    IsBlockEncoding (toAncSys (swapRC b q * (liftQ Q)ᴴ * liftP P)) (0, 0, 0, 0)
      (Real.sqrt (rmax A * cmax A)) 0 (embedTL (2 ^ b) A) := by sorry

end NeutronDiffQ
