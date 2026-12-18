-- Prove2me | Theorems.hex_e1.hex_2c.Thm_UnivCQCoding_proposition_S_16
-- name    : UnivCQCoding.proposition_S_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:00.244288+00:00
-- url     : https://prove2.me/theorems/e12c910c-785e-5271-b96e-40a936878e61
-- title:
--   Proposition S.16 — n-letter bound $\operatorname{Tr}[\rho_{x^n}\hat T_Y(x^n)^{-s}]\le p_{n,P}^{-s}e^{n\varepsilon}e^{-nsI^{{\rm Aug},\mathbb M}_\alpha}$
-- statement:
--   **Proposition S.16** (Upper bound by the measured Rényi Augustin information). Fix $\alpha\in[1/2,1)$, $s=(1-\alpha)/\alpha$, $\varepsilon\in\mathbb R$, an $n$-type $P$ and a cq channel $W$ on $\mathbb C^d$. Suppose a family $\{Y_x\}$ of positive definite matrices satisfies
--
--   $$\Big(\prod_x\operatorname{Tr}[\rho_xY_x^{-s}]^{P(x)}\Big)\Big\|\sum_xP(x)Y_x\Big\|^s\le e^\varepsilon\exp\big[-sI^{{\rm Aug},\mathbb M}_\alpha(P;W)\big].$$
--
--   With $T_Y(x^n)=\bigotimes_iY_{x_i}$, $\bar T_Y=|T^n_P|^{-1}\sum_{x^n\in T^n_P}T_Y(x^n)$, $\hat T_Y(x^n)=T_Y(x^n)/\|\bar T_Y\|$ and $p_{n,P}=P^{\otimes n}(T^n_P)$,
--
--   $$\operatorname{Tr}\big[\rho_{x^n}\hat T_Y(x^n)^{-s}\big]\le p_{n,P}^{-s}e^{n\varepsilon}\exp\big[-nsI^{{\rm Aug},\mathbb M}_\alpha(P;W)\big]\qquad\forall x^n\in T^n_P.$$
--
--   Differences from the source:
--   - reading: "a family of positive semidefinite matrices $\{Y_x\}$" → positive definite $Y_x$; reason: $Y_x^{-s}$ and $\hat T_Y^{-s}$ require invertibility; Theorem S.15 (A8), (C24) and the proof of Theorem S.9 use $Y_x>0$
--   - encoding: $\bigotimes_{i=1}^N$ in (C40) → $\bigotimes_{i=1}^n$; reason: typo: the string has length $n$
--   - encoding: real-valued inequalities → both sides in $[0,\infty]$ (`ENNReal.ofReal`, `EReal.exp`); reason: the information is an extended real; on finite values the same inequality
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.16, p. 24

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
import Definitions.hex_db.hex_0f.Def_UnivCQCoding_UniversalDecoder

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.16** (Upper bound by the measured Rényi Augustin information;
arXiv:2610.01941v1, Proposition S.16, p. 24). Fix `α ∈ [1/2, 1)` and `s = (1−α)/α`. Suppose that
a family `{Yₓ}` of positive definite matrices satisfies
`(∏ₓ Tr[ρₓ Yₓ^{−s}]^{P(x)}) ‖∑ₓ P(x) Yₓ‖^s ≤ e^ε exp[−s I^{Aug,𝕄}_α(P;W)]` (C39).
With `T_Y`, `T̄_Y`, `T̂_Y` as in (C40) and `p_{n,P} = P^{⊗n}(T^n_P)`,
`Tr[ρ_{xⁿ} T̂_Y(xⁿ)^{−s}] ≤ p_{n,P}^{−s} e^{nε} exp[−n s I^{Aug,𝕄}_α(P;W)]` (C41)
for every `xⁿ ∈ T^n_P`.

`P` is an `n`-type (the same `P` in (C39)-(C41)); `ε` real; `W` a cq channel on `ℂ^d`. Values in
`[0, ∞]` (`EReal.exp`), `‖·‖` the operator norm, negative powers by functional calculus. -/
theorem proposition_S_16 {X : Type*} [Fintype X] [DecidableEq X] (d n : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsNType n P) (α : ℝ) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (ε : ℝ)
    (Y : X → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ x, (Y x).PosDef)
    (hC39 : ENNReal.ofReal ((∏ x, retr (W x * mpow (Y x) (-((1 - α) / α))) ^ P x) *
        opNorm (∑ x, (P x : ℂ) • Y x) ^ ((1 - α) / α)) ≤
      ENNReal.ofReal (Real.exp ε) * EReal.exp (-(((1 - α) / α : ℝ) : EReal) * augMeasured α P W)) :
    ∀ x ∈ typeClass n P,
      ENNReal.ofReal (retr (chanOut W x * mpow (opThat n P Y x) (-((1 - α) / α)))) ≤
        ENNReal.ofReal (typeProb n P ^ (-((1 - α) / α)) * Real.exp (n * ε)) *
          EReal.exp (-((n * ((1 - α) / α) : ℝ) : EReal) * augMeasured α P W) := by sorry

end UnivCQCoding
