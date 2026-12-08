-- Prove2me | Theorems.hex_e5.hex_39.Thm_DepolGaussian_theorem_1
-- name    : DepolGaussian.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:17.512304+00:00
-- url     : https://prove2.me/theorems/e539bc88-3770-5f37-9a00-6c39d5fb7ba2
-- title:
--   Theorem 1: $\mathcal D_\eta^{\otimes M}(X)=\bigoplus_Np_N\Phi^\eta_{M\to N}(X)\otimes I_{M,N}/m_{M,N}$ with quantum channels $\Phi^\eta_{M\to N}$ and the probability distribution (9)
-- statement:
--   Let $0\le\eta\le1$ and $M\in\mathbb N$. Under the Schur–Weyl decomposition $(\mathbb C^2)^{\otimes M}\cong\bigoplus_NQ_{M,N}\otimes P_{M,N}$, realized by a unitary $W:\bigoplus_N\mathrm{Sym}^N(\mathbb C^2)\otimes\mathbb C^{m_{M,N}}\to(\mathbb C^2)^{\otimes M}$ with $W^\dagger A^{\otimes M}W=\bigoplus_N(\det A)^{(M-N)/2}S_N(A)\otimes I_{M,N}$ for all $A$ (Eq. (4)), every operator $X\in L(\mathrm{Sym}^M(\mathbb C^2))$ satisfies
--   $$\mathcal D_\eta^{\otimes M}(X)=\bigoplus_Np_N\,\Phi^\eta_{M\to N}(X)\otimes\frac{I_{M,N}}{m_{M,N}},\qquad(8)$$
--   where each $\Phi^\eta_{M\to N}:L(\mathrm{Sym}^M(\mathbb C^2))\to L(\mathrm{Sym}^N(\mathbb C^2))$ is a quantum channel and $\{p_N\}_N$ is a probability distribution, with, for $\eta>0$,
--   $$p_N=m_{M,N}\Big(\frac{1-\eta^2}4\Big)^{\frac{M-N}2}\frac{(1+\eta)^{N+1}-(1-\eta)^{N+1}}{2^{N+1}\eta},\qquad m_{M,N}=\binom M{\frac{M-N}2}-\binom M{\frac{M-N}2-1}.\qquad(9),(3)$$
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - encoding: '≅' in (8) and 'for some quantum channels Φ^η_{M→N}' → ∃ unitary W with W† A^{⊗M} W = ⊕_N (det A)^{(M−N)/2} S_N(A) ⊗ I for all A, and W† D_η^{⊗M}(X) W = ⊕_N (p_N/m_{M,N}) Φ^η_{M→N}(X) ⊗ I, with the specific Φ^η_{M→N} of (7) (condChannel), each CPTP; reason: the paper identifies Q_{M,N} with Sym^N(C²) as GL(2)-representations (p. 3); with such W the blocks, hence the channels, are unique, so 'some channels' is the channels of (7)
--   - reading: no η range printed; (9) divides by η → 0 ≤ η ≤ 1, with (9) asserted for 0 < η; reason: (9) is undefined at η = 0, so only the clause (9) is conditioned on η > 0; the decomposition (8), the channel property and the probability distribution are asserted on the whole standing range η ∈ [0,1] (p. 9), and the η = 0 value of p_N is Lemma II.2's (II.4)
--   - encoding: Φ^η_{M→N} on blocks with p_N = 0 (η = 1, N < M) → the replacement channel X ↦ Tr(X)|D^N_0⟩⟨D^N_0|; reason: such a block has coefficient 0 in (8) and any channel satisfies (8) there
-- source:
--   arXiv:2609.39747v3, Theorem 1, p. 2

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

open Matrix

namespace DepolGaussian

/-- Theorem 1 (arXiv:2609.39747v3, pp. 2–3; Theorem II.3, p. 12). Let `η ∈ [0,1]` and `M ∈ ℕ`.
There is a unitary `W : ⊕_N Sym^N(ℂ²) ⊗ ℂ^{m_{M,N}} → (ℂ²)^{⊗M}` (sum over the sectors
`N ≡ M mod 2`, `N ≤ M`) realizing the Schur–Weyl decomposition (2), (4), i.e.
`W† A^{⊗M} W = ⊕_N (det A)^{(M−N)/2} S_N(A) ⊗ I_{M,N}` for every `A ∈ L(ℂ²)`, such that for every
operator `X ∈ L(Sym^M(ℂ²))`
`W† D_η^{⊗M}(X) W = ⊕_N p_N Φ^η_{M→N}(X) ⊗ I_{M,N}/m_{M,N}` (8);
each `Φ^η_{M→N} : L(Sym^M(ℂ²)) → L(Sym^N(ℂ²))` is a quantum channel; and `{p_N}_N` is a
probability distribution, with, for `η > 0`,
`p_N = m_{M,N} ((1−η²)/4)^{(M−N)/2} ((1+η)^{N+1} − (1−η)^{N+1})/(2^{N+1} η)` (9),
`m_{M,N} = C(M,(M−N)/2) − C(M,(M−N)/2 − 1)` (3). -/
theorem theorem_1 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M : ℕ) :
    (∃ W : Matrix (Fin M → Fin 2) (Σ N : Sector M, Fin ((N.1 : ℕ) + 1) × Fin (multN M N.1)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        Wᴴ * tpow A M * W = blockDiagonal' (fun N : Sector M =>
          (A.det ^ ((M - (N.1 : ℕ)) / 2)) •
            kroneckerMap (· * ·) (Sn N.1 A) (1 : Matrix (Fin (multN M N.1)) (Fin (multN M N.1)) ℂ))) ∧
      (∀ X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ,
        Wᴴ * mapTpow (depol η) M (symLift M X) * W = blockDiagonal' (fun N : Sector M =>
          ((pN η M N.1 / multN M N.1 : ℝ) : ℂ) •
            kroneckerMap (· * ·) (condChannel η M N.1 X)
              (1 : Matrix (Fin (multN M N.1)) (Fin (multN M N.1)) ℂ)))) ∧
    (∀ N : Sector M, IsCPTP (condChannel η M N.1)) ∧
    (0 < η → ∀ N : Sector M, pN η M N.1 = (multN M N.1 : ℝ) * ((1 - η ^ 2) / 4) ^ ((M - (N.1 : ℕ)) / 2) *
        ((1 + η) ^ ((N.1 : ℕ) + 1) - (1 - η) ^ ((N.1 : ℕ) + 1)) / (2 ^ ((N.1 : ℕ) + 1) * η)) ∧
    (∀ N : Sector M, 0 ≤ pN η M N.1) ∧
    ∑ N : Sector M, pN η M N.1 = 1 := by sorry

end DepolGaussian
