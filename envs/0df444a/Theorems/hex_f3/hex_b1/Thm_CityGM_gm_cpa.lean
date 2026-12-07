-- Prove2me | Theorems.hex_f3.hex_b1.Thm_CityGM_gm_cpa
-- name    : CityGM.gm_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:54.162489+00:00
-- url     : https://prove2.me/theorems/f3b14d11-b978-54e4-91a2-d55cb944f14f
-- title:
--   Goldwasser–Micali is IND-CPA secure under QR
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes. In the IND-CPA game for bitwise $\ell$-bit GM encryption, the public key $x$ is uniform in $\mathcal{PQR}_N$; the adversary $A$ chooses $m_0, m_1 \in \{0,1\}^\ell$ from $x$, receives $(x^{m_{b,i}} r_i^2)_{i<\ell}$ for a uniform bit $b$ and uniform units $r_i$, and outputs a guess. Let $\mathsf{Adv}^{\mathrm{cpa}}(A) = |2\Pr[A \text{ wins}] - 1|$. The fixed reduction $\mathsf{gmRed}(A)$ uses its challenge $z$ as the public key, encrypts $m_b$ for a uniform $b$ and outputs $1$ iff $A$ guesses $b$. Then\n$$\mathsf{Adv}^{\mathrm{cpa}}(A) = 2\,\big|\Pr_{z \gets \mathcal{QR}_N}[\mathsf{gmRed}(A)(z)=1] - \Pr_{z \gets \mathcal{PQR}_N}[\mathsf{gmRed}(A)(z)=1]\big|.$$
-- source:
--   Goldwasser–Micali, "Probabilistic encryption", JCSS 28(2), 1984, https://doi.org/10.1016/0022-0000(84)90070-9 Thm 5.1; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering) Thm 15.29

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem gm_cpa (k : Key) (ℓ : ℕ) (A : CPAAdv k.N ℓ) :
    advCPA k A = 2 * advQR k (gmRed A) := by sorry
end CityGM
