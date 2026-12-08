-- Prove2me | Theorems.hex_fc.hex_6c.Thm_CitySIS_com_binding
-- name    : CitySIS.com_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.436241+00:00
-- url     : https://prove2.me/theorems/fc6c6b8d-a139-508c-a0e1-910f8e7cc332
-- title:
--   Binding of the commitment $\mathsf{Com}_A(\mu;\rho) = A(\mu \Vert \rho)$ from $\mathrm{SIS}_1$
-- statement:
--   Let $q \ge 1$ and let the key $A = [A_1 \mid A_2]$ be uniform in $\mathbb{Z}_q^{n\times(\iota_1 \sqcup \iota_2)}$. The commitment to $\mu \in \{0,1\}^{\iota_1}$ with randomness $\rho \in \{0,1\}^{\iota_2}$ is $\mathsf{Com}_A(\mu;\rho) = A_1\mu + A_2\rho \bmod q$. For every binding adversary $C$, which on input $A$ outputs two openings $(\mu,\rho)$, $(\mu',\rho')$ and wins if $\mu \ne \mu'$ and the commitments agree, the solver that outputs $(\mu\Vert\rho) - (\mu'\Vert\rho')$ satisfies $$\mathsf{Adv}^{\mathrm{bind}}(C) \le \mathsf{Adv}^{\mathrm{sis}}_1(\mathsf{crRed}(\mathsf{bindRed}(C))).$$
-- source:
--   A. Kawachi, K. Tanaka, K. Xagawa, Concurrently secure identification schemes based on the worst-case hardness of lattice problems, ASIACRYPT 2008, https://doi.org/10.1007/978-3-540-89255-7_23 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Binding of the commitment `Com_A(μ; ρ) = A (μ ‖ ρ)` from SIS** (Kawachi–Tanaka–Xagawa
2008). For every binding adversary `C`, the fixed `SIS_1` solver `crRed (bindRed C)`, which
outputs `(μ ‖ ρ) - (μ' ‖ ρ')`, succeeds whenever `C` does. -/
theorem com_binding {q n : ℕ} [NeZero q] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C : BindAdv q n ι₁ ι₂) :
    advBind C ≤ advSIS 1 (crRed (bindRed C)) := by
  sorry

end CitySIS
