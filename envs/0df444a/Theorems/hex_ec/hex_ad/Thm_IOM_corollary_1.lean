-- Prove2me | Theorems.hex_ec.hex_ad.Thm_IOM_corollary_1
-- name    : IOM.corollary_1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T12:57:28.372705+00:00
-- url     : https://prove2.me/theorems/ecad9f0e-f5f3-4ad8-860d-fde6fcb074ab
-- title:
--   Corollary 1 — the counter-collision bound 2^22(ℓ_N + 1)/2^n
-- statement:
--   Let $0 \le r \le 2^{32} - 1$, let $N_1 \ne N_2$ be nonces in GCM's domain ($1 \le |N_i| \le 2^{64} - 1$) with $|N_1|, |N_2| \ne 96$, and let $\ell_N$ be a natural number with $|N_1|_{128}, |N_2|_{128} \le \ell_N$. Then
--   $$\Pr_L[\mathsf{Coll}_L(r, N_1, N_2)] \le 2^{22}(\ell_N + 1)/2^{128},$$
--   where $\mathsf{Coll}_L(r, N_1, N_2)$ is the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^{128}$ and $\Pr_L$ is over $L$ uniform on 128-bit blocks.
--
--   **Formalization note.** The hypothesis $|N_i| \le 2^{64} - 1$ is GCM's domain for nonces (p. 3), which the corollary leaves implicit, as Lemma 2 does.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 10, Corollary 1

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem corollary_1 (r : ℕ) (hr : r ≤ 2 ^ 32 - 1) (N₁ N₂ : Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) :
    probL (fun L => Coll L r N₁ N₂) ≤ 2 ^ 22 * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM
