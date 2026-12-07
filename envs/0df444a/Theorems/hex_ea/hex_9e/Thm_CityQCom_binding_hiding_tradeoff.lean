-- Prove2me | Theorems.hex_ea.hex_9e.Thm_CityQCom_binding_hiding_tradeoff
-- name    : CityQCom.binding_hiding_tradeoff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:49.473131+00:00
-- url     : https://prove2.me/theorems/ea9e04be-ed4a-558d-a64a-55df5bf599d1
-- title:
--   Statistically far commitment states give statistical binding: $\mathrm{bind}+\mathrm{hide}^2\le1$
-- statement:
--   Let $S=(\psi_0,\psi_1)$ be a canonical quantum bit commitment on $C\otimes R$ with reduced states $\rho_b=\operatorname{tr}_R|\psi_b\rangle\langle\psi_b|$. For every honest-binding attack $(\tau,U)$ ($\tau$ a unit vector on $Z$, $U$ unitary on $R\otimes Z$) and every effect $0\le E\le1$ on $C$,
--   $$\|(|\psi_1\rangle\langle\psi_1|\otimes1_Z)(1_C\otimes U)|\psi_0\rangle|\tau\rangle\|^2\;+\;\bigl(\operatorname{tr}(E\rho_0)-\operatorname{tr}(E\rho_1)\bigr)^2\;\le\;1.$$
--
--   In particular, if $(\rho_0,\rho_1)$ are $\delta$-far in trace distance (e.g. an EFI pair, with $\psi_0,\psi_1$ purifications), the canonical commitment built from purifications is statistically binding: every binding attack succeeds with probability at most $1-\delta^2$. Hiding of this commitment is exactly the computational indistinguishability of $\rho_0,\rho_1$. This is the information-theoretic core of the EFI ⇒ statistically binding commitment direction of Brakerski, Canetti and Qian.
-- source:
--   Brakerski–Canetti–Qian, On the Computational Hardness Needed for Quantum Cryptography, ITCS 2023, https://eprint.iacr.org/2022/1181 (EFI ⇒ commitments); Yan, ASIACRYPT 2022, https://eprint.iacr.org/2020/1488

import Mathlib
import Definitions.hex_34.hex_62.Def_CityQCom

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-- **Statistical binding from statistically far commitment states** (the EFI ⇒ statistically
binding commitment direction of Brakerski–Canetti–Qian, ITCS 2023; see also Yan 2022). For a
valid canonical commitment `S`, every valid honest-binding attack `A` and every effect `E` on
the commitment register,
`bindAdv S A + hideAdv S E ^ 2 ≤ 1`.
In particular, if `ρ₀, ρ₁` (e.g. an EFI pair, with `ψ₀, ψ₁` purifications of it) are
`δ`-far in trace distance, every binding attack succeeds with probability at most `1 − δ²`. -/
theorem binding_hiding_tradeoff {C R : Type} [Fintype C] [DecidableEq C] [Fintype R]
    [DecidableEq R] (S : Commitment C R) (hS : S.IsValid) (A : BindAttack R) (hA : A.IsValid)
    (E : Matrix C C ℂ) (hE : IsEffect E) :
    bindAdv S A + hideAdv S E ^ 2 ≤ 1 := by
  sorry

end CityQCom
