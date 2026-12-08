-- Prove2me | Theorems.hex_ef.hex_da.Thm_UnivCQCoding_theorem_S_15
-- name    : UnivCQCoding.theorem_S_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:21.207482+00:00
-- url     : https://prove2.me/theorems/efdab545-44f3-591d-bb90-f0fee672fca2
-- title:
--   Theorem S.15 (corrected: exponent signs in (C19)) — dual form of the measured Augustin information
-- statement:
--   **Theorem S.15** (Dual form of the measured Augustin information; corrected). Let $\alpha\in[1/2,1)$ and $s=(1-\alpha)/\alpha$. For every finite ensemble $(P,\{\rho_x\})$ on $\mathbb C^d$, including ensembles with singular states,
--
--   $$\exp\big[-s\,I^{{\rm Aug},\mathbb M}_\alpha(P;W)\big]=\inf_{Y_x>0\ \forall x\in\mathcal X}\Big(\prod_x\big(\operatorname{Tr}[\rho_xY_x^{-s}]\big)^{P(x)}\Big)\Big\|\sum_xP(x)Y_x\Big\|^{s}.$$
--
--   $I^{{\rm Aug},\mathbb M}_\alpha$ is the measured Rényi Augustin information (A12) and $\|\cdot\|$ the operator norm.
--
--   Differences from the source:
--   - correction: (C19): $\exp[-\frac{\alpha-1}\alpha I^{{\rm Aug},\mathbb M}_\alpha]=\inf_Y(\prod_x\operatorname{Tr}[\rho_xY_x^{-\frac{\alpha-1}\alpha}]^{P(x)})\|\sum_xP(x)Y_x\|^{\frac{\alpha-1}\alpha}$ → the three exponents use $s=(1-\alpha)/\alpha$: $\exp[-sI]$, $Y_x^{-s}$, $\|\cdot\|^{s}$; reason: the paper's own uses have this sign: Proposition S.16 (C39), p. 24, writes $\operatorname{Tr}[\rho_xY_x^{-s}]$, $\|\sum P(x)Y_x\|^s$ and $\exp[-sI]$ with $s=(1-\alpha)/\alpha$; the proof (C20)-(C24) needs $t\mapsto t^{-s}$ operator convex for $0<s\le1$; (C33) gives $\max_\sigma\prod Q^{\mathbb M P(x)}=\exp[(\alpha-1)I]$, whose $1/\alpha$ power is $\exp[-sI]$. Counterexample to the printed form: two letters of positive weight, $Y_{x_0}=\varepsilon I$, $Y_x=I$ otherwise; the printed right side tends to $0$ as $\varepsilon\to0$ while its left side $\exp[sI]\ge1$. No case is excluded
--   - reading: infimum over $Y_x\ge0$ → infimum over positive definite $Y_x$; reason: $Y_x^{-s}$ is undefined for singular $Y_x$; (A8) and (C24) take $Y>0$
--   - encoding: real-valued identity → both sides in $[0,\infty]$ (`EReal.exp` of the extended-real information; `ENNReal.ofReal` of the objective); reason: the information is an extended real; on finite values this is the same identity
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Theorem S.15, p. 21

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Theorem S.15** (Dual form of the measured Augustin information; arXiv:2610.01941v1,
Theorem S.15, p. 21; corrected exponent signs). Let `α ∈ [1/2, 1)` and `s = (1−α)/α`. For every
finite ensemble `(P, {ρₓ})`, including ensembles with singular states,
`exp[−s I^{Aug,𝕄}_α(P;W)] = inf_{Yₓ > 0 ∀x} (∏ₓ Tr[ρₓ Yₓ^{−s}]^{P(x)}) ‖∑ₓ P(x) Yₓ‖^{s}`.

(The printed (C19) has `−(α−1)/α` in the exponential and `(α−1)/α` in the two powers, i.e. the
opposite sign of `s`; see the Differences list.) `I^{Aug,𝕄}_α` is the measured Rényi Augustin
information (A12); `‖·‖` is the operator norm; `Y^{−s}` by functional calculus. Both sides are
in `[0, ∞]` (`EReal.exp`; the infimum is over positive definite families). -/
theorem theorem_S_15 {X : Type*} [Fintype X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsProb P) (α : ℝ) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) :
    EReal.exp (-(((1 - α) / α : ℝ) : EReal) * augMeasured α P W) =
      ⨅ Y : {Y : X → Matrix (Fin d) (Fin d) ℂ // ∀ x, (Y x).PosDef},
        ENNReal.ofReal ((∏ x, retr (W x * mpow (Y.1 x) (-((1 - α) / α))) ^ P x) *
          opNorm (∑ x, (P x : ℂ) • Y.1 x) ^ ((1 - α) / α)) := by sorry

end UnivCQCoding
