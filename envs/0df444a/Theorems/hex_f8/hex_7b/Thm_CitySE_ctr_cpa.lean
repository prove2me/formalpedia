-- Prove2me | Theorems.hex_f8.hex_7b.Thm_CitySE_ctr_cpa
-- name    : CitySE.ctr_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:06.923412+00:00
-- url     : https://prove2.me/theorems/f87b2d9a-531b-51cf-b137-f35ceaf36916
-- title:
--   Randomized counter mode is IND-CPA secure
-- statement:
--   Let $F$ be a function family $\mathbb{Z}_N\to R$ with $R$ a finite additive group, and let $\ell\le N$. For every encryption budget $q_E$ and every IND-CPA adversary $A$ against randomized counter mode with $\ell$-block messages,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{ctr}}(A)\le \mathrm{Adv}^{\mathrm{prf}}_F(B_0)+\mathrm{Adv}^{\mathrm{prf}}_F(B_1)+\frac{q_E(q_E-1)(2\ell-1)}{2N},$$
--   where $B_b=\mathrm{ctrRed}(A,b)$ is the fixed reduction that simulates the game with challenge bit $b$ (it makes at most $q_E\ell$ oracle queries). The last term bounds the probability that two of the $q_E$ counter intervals $\{r_i,\dots,r_i+\ell-1\}\subseteq\mathbb{Z}_N$ overlap; the hypothesis $\ell\le N$ keeps the counters of one message distinct.
-- source:
--   Bellare, Desai, Jokipii, Rogaway, A Concrete Security Treatment of Symmetric Encryption, FOCS 1997, https://cseweb.ucsd.edu/~mihir/papers/sym-enc.html (randomized counter mode, "CTR$")

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **Randomized counter mode is IND-CPA secure** (Bellare–Desai–Jokipii–Rogaway 1997).
Let `F : ZMod N → R` be a function family with `ℓ ≤ N`. For every budget `qE` and every
IND-CPA adversary `A` against `ctr N ℓ F`,
`advCPA ≤ advPRF(F, ctrRed A false) + advPRF(F, ctrRed A true) + qE(qE-1)(2ℓ-1)/(2N)`. -/
theorem ctr_cpa (N ℓ qE : ℕ) [NeZero N] {R : Type} [AddCommGroup R] [Fintype R]
    [DecidableEq R] (hℓ : ℓ ≤ N) (F : PRF (ZMod N) R)
    (A : OAdv ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) :
    advCPA (ctr N ℓ F) qE A ≤
      advPRF F (ctrRed N ℓ qE A false) + advPRF F (ctrRed N ℓ qE A true) +
        ((qE * (qE - 1) * (2 * ℓ - 1) : ℕ) : ℝ) / (2 * N) := by sorry

end CitySE
