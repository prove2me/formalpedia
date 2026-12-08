-- Prove2me | Theorems.hex_f0.hex_6c.Thm_MeasSmoothPA_proposition_26
-- name    : MeasSmoothPA.proposition_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:20.728278+00:00
-- url     : https://prove2.me/theorems/f06c9b69-e4a1-531b-bb8d-a3463f45aca1
-- title:
--   Proposition 26 — strong converse exponent: lower bounds (158) (Petz) and (159) (sandwiched), achievability (160)
-- statement:
--   **Proposition 26.** The strong converse exponent of quantum privacy amplification must satisfy
--   $$\liminf_{n\to\infty}-\frac1n\log\big(1-\varepsilon(\rho_{XE}^{\otimes n},nR)\big)\ge\sup_{\alpha\in(0,1)}\frac{\alpha-1}{2-\alpha}\big(\bar H_\alpha^\downarrow(X|E)_\rho-R\big)\tag{158}$$
--   and
--   $$\liminf_{n\to\infty}-\frac1n\log\big(1-\varepsilon(\rho_{XE}^{\otimes n},nR)\big)\ge\sup_{\alpha\in(0,1)}(\alpha-1)\big(\tilde H_\alpha^\downarrow(X|E)_\rho-R\big).\tag{159}$$
--   Furthermore, there exists a sequence of randomness extraction protocols that gives an achievability bound of
--   $$\limsup_{n\to\infty}-\frac1n\log\big(1-\varepsilon(\rho_{XE}^{\otimes n},nR)\big)\le\sup_{\alpha\in(0,1)}\frac{\alpha-1}\alpha\big(\bar H_\alpha^\uparrow(X|E)_\rho-R\big).\tag{160}$$
--
--   **Formalization Note** For a CQ state $\rho_{XE}$ and any real rate $R$, with $|\mathcal Z_n|=\lceil\exp(nR)\rceil$. The three bounds are one conjunction in `EReal`. (160) is stated for the best error $\varepsilon(\rho^{\otimes n},nR)$, which is the error of the best protocol at that size.
--
--   Differences from the source:
--   - reading: the statement does not name ρ_XE → any CQ state ρ_XE (hypothesis IsCQState ρ); reason: Sections IV-V concern a CQ state ρ_XE throughout (p. 9), as Theorem 14 and Proposition 21 state explicitly
--   - reading: the rate R is not quantified → every real R; reason: the statement is made for a given rate R with no range (pp. 39-40)
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - reading: ℓ_{ε_n}(ρ^{⊗n}) = nR, ε(ρ^{⊗n}, nR): output size exp(nR) → output alphabet Fin ⌈exp(nR)⌉ for every n; reason: exp(nR) need not be an integer; ⌈·⌉ changes log|Z_n| by at most log 2 and no exponent (planning reading, BRIEF.json pitfalls)
--   - reading: (160) 'there exists a sequence of randomness extraction protocols that gives an achievability bound of limsup … ε(ρ^{⊗n}, nR) …' → the limsup bound on the best error ε(ρ^{⊗n}, nR) itself; reason: (160) is printed for ε(ρ^{⊗n}, nR) = min_f, so it is a statement about the best protocols; the existence clause adds nothing
--   - encoding: −(1/n) log ε_n with liminf/limsup and sup over α → EReal: −((1/n : ℝ) : EReal) * ENNReal.log (ofReal ε_n), Filter.liminf/limsup atTop, ⨆ over the α-interval; reason: −log 0 = +∞ and the suprema may be +∞; the n = 0 term does not affect liminf/limsup
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Proposition 26, p. 40

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Proposition 26** (Strong converse exponent; Regula–Tomamichel, arXiv:2603.04493v5,
Proposition 26, p. 40). For any classical–quantum state `ρ_XE` and any rate `R`, with
`ε(ρ^{⊗n}, nR)` the best error (153) at output size `|Z_n| = ⌈exp(nR)⌉`:

(158) `liminf_n -(1/n) log(1 - ε(ρ^{⊗n}, nR)) ≥ sup_{α∈(0,1)} (α-1)/(2-α) (H̄_α^↓(X|E)_ρ - R)`;

(159) `liminf_n -(1/n) log(1 - ε(ρ^{⊗n}, nR)) ≥ sup_{α∈(0,1)} (α-1) (H̃_α^↓(X|E)_ρ - R)`;

(160) `limsup_n -(1/n) log(1 - ε(ρ^{⊗n}, nR)) ≤ sup_{α∈(0,1)} (α-1)/α (H̄_α^↑(X|E)_ρ - R)`
(the paper's achievability "there exists a sequence of protocols", stated for the best error).

`H̄` Petz, `H̃` sandwiched; values in `EReal`. -/
theorem proposition_26 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) (R : ℝ) :
    (⨆ α ∈ Set.Ioo (0 : ℝ) 1,
        (((α - 1) / (2 - α) : ℝ) : EReal) * (petzDown α (cqOp ρ) - (R : EReal))) ≤
      Filter.liminf (fun n : ℕ => -(((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (1 - optErr (cqPow ρ n) ⌈Real.exp (n * R)⌉₊))) Filter.atTop ∧
    (⨆ α ∈ Set.Ioo (0 : ℝ) 1,
        ((α - 1 : ℝ) : EReal) * (sandDown α (cqOp ρ) - (R : EReal))) ≤
      Filter.liminf (fun n : ℕ => -(((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (1 - optErr (cqPow ρ n) ⌈Real.exp (n * R)⌉₊))) Filter.atTop ∧
    Filter.limsup (fun n : ℕ => -(((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (1 - optErr (cqPow ρ n) ⌈Real.exp (n * R)⌉₊))) Filter.atTop ≤
      ⨆ α ∈ Set.Ioo (0 : ℝ) 1,
        (((α - 1) / α : ℝ) : EReal) * (petzUp α (cqOp ρ) - (R : EReal)) := by sorry

end MeasSmoothPA
