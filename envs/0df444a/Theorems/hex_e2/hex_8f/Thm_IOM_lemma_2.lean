-- Prove2me | Theorems.hex_e2.hex_8f.Thm_IOM_lemma_2
-- name    : IOM.lemma_2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:51:28.45366+00:00
-- url     : https://prove2.me/theorems/e28f5f80-88f2-4fb8-a8bb-749b97eeed87
-- title:
--   Lemma 2 — the counter-collision bound α_r(ℓ_N + 1)/2^n
-- statement:
--   Let $0 \le r \le 2^{32} - 1$, let $N_1 \ne N_2$ be nonces in GCM's domain ($1 \le |N_i| \le 2^{64} - 1$) with $|N_1|, |N_2| \ne 96$, and let $\ell_N$ be a natural number with $|N_1|_{128}, |N_2|_{128} \le \ell_N$. Then
--   $$\Pr_L[\mathsf{Coll}_L(r, N_1, N_2)] \le \alpha_r(\ell_N + 1)/2^{128},$$
--   where $\mathsf{Coll}_L(r, N_1, N_2)$ is the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^{128}$, $\Pr_L$ is over $L$ uniform on 128-bit blocks, and $\alpha_r$ is the number of distinct strings $\mathsf{str}_{32}(\mathsf{int}(Y) + r \bmod 2^{32}) \oplus Y$, $Y \in \{0,1\}^{32}$.
--
--   **Formalization note.** The hypothesis $|N_i| \le 2^{64} - 1$ is GCM's domain for nonces (p. 3), which the lemma leaves implicit.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 9, Lemma 2

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem lemma_2 (r : ℕ) (hr : r ≤ 2 ^ 32 - 1) (N₁ N₂ : Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) :
    probL (fun L => Coll L r N₁ N₂) ≤ alpha r * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM
