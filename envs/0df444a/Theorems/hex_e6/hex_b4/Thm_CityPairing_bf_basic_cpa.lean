-- Prove2me | Theorems.hex_e6.hex_b4.Thm_CityPairing_bf_basic_cpa
-- name    : CityPairing.bf_basic_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:26.8147+00:00
-- url     : https://prove2.me/theorems/e6b4e703-ff6d-5c98-b879-df606c25cd15
-- title:
--   Boneh–Franklin BasicIdent is IND-ID-CPA in the random-oracle model under BDH
-- statement:
--   For every adversary $A$ against BasicIdent with at most $q_E$ private-key extraction queries and $q_H\ge1$ answered $H_2$-queries (any number of $H_1$-queries; $H_1\colon ID\to G$ and $H_2\colon G_T\to W$ uniformly random functions; the challenge identity is chosen adaptively and may not be extracted): $$\bigl|\Pr[A\Rightarrow1\mid b=0]-\Pr[A\Rightarrow1\mid b=1]\bigr|\le e\,(1+q_E)\,q_H\cdot\mathrm{Adv}^{\mathrm{bdh}}(\mathrm{ibeRed}(q_E+1,q_E,q_H,A)),$$ where $\mathrm{ibeRed}$ is the fixed reduction: on $(X,Y,Z)=(aP,bP,cP)$ it sets $P_{pub}=X$, programs $H_1(id)=Y+\rho(id)P$ with probability $1/(q_E+1)$ and $\rho(id)P$ otherwise, extracts with $\rho(id)X$, answers the challenge with $(Z,V)$ for uniform $V$, and outputs a uniformly chosen logged $H_2$-query minus $\rho(id^*)\cdot e(X,Z)$.
-- source:
--   D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BasicIdent is IND-ID-CPA in the random-oracle model under BDH (BF03 Theorem 4.1).** For
every adversary `A` with at most `qE` private-key extraction queries and `qH` answered
`H₂`-queries (any number of `H₁`-queries), the distinguishing advantage is at most
`e · (1 + qE) · qH` times the BDH advantage of the fixed reduction
`ibeRed B (qE + 1) qE qH A`. -/
theorem bf_basic_cpa {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    [Fintype GT] [DecidableEq GT] {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    {ID : Type} [Fintype ID] [DecidableEq ID] (B : BilinGroup p G GT) (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) :
    advIBE B qE qH A ≤
      Real.exp 1 * (qE + 1) * qH * advBDH B (ibeRed B (qE + 1) qE qH A) := by sorry

end CityPairing
