-- Prove2me | Theorems.hex_fe.hex_c3.Thm_MeasSmoothPA_corollary_25
-- name    : MeasSmoothPA.corollary_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:06.577543+00:00
-- url     : https://prove2.me/theorems/fec3988e-071c-52fc-a863-3c48474e8bbc
-- title:
--   Corollary 25 (corrected: the boundary rate $R=H_{\min}^\downarrow(X|E)_\rho$ is excluded) — error-exponent converse (154)
-- statement:
--   **Corollary 25.** The error exponent of any randomness extraction protocol must satisfy
--   $$\limsup_{n\to\infty}-\frac1n\log\varepsilon(\rho_{XE}^{\otimes n},nR)\le\sup_{\alpha>1}(\alpha-1)\big(\tilde H_\alpha^\downarrow(X|E)_\rho-R\big),\tag{154}$$
--   where $\varepsilon(\rho_{XE},\log|\mathcal Z|)=\min_f\frac12\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\|_1$ (153). The Lean statement requires $R\neq H_{\min}^\downarrow(X|E)_\rho$ (see the correction below).
--
--   **Formalization Note** For a CQ state $\rho_{XE}$ and a real rate $R\neq H_{\min}^\downarrow(X|E)_\rho$, with $|\mathcal Z_n|=\lceil\exp(nR)\rceil$; limsup and sup in `EReal`.
--
--   Differences from the source:
--   - correction: (154) for every rate R → (154) for every rate R ≠ H_min^↓(X|E)_ρ = −D_max(ρ_XE‖𝟙_X ⊗ ρ_E); reason: counterexample at R = H_min^↓: X a uniform bit, E trivial, R = log 2; a bijective hash X^n → Z_n (|Z_n| = 2^n) gives ε(ρ^{⊗n}, nR) = 0, so the left side is +∞, while H̃_α^↓(X|E)_ρ = log 2 for all α makes the right side 0. The proof (p. 39) applies Proposition 21, which needs ε_n ∈ (0, 1). For R > H_min^↓, ε_n > 0 for all n (ε_n = 0 forces H_min^↓(X|E) ≥ (1/n) log|Z_n| ≥ R by Lemma 22 at smoothing 0 and additivity of D_max), so the paper's proof applies; for R < H_min^↓ the right side is +∞ because H̃_α^↓ ≥ H_min^↓. Excluded case: exactly R = H_min^↓(X|E)_ρ (recorded in DISPROOF.md)
--   - reading: the statement does not name ρ_XE → any CQ state ρ_XE (hypothesis IsCQState ρ); reason: Sections IV-V concern a CQ state ρ_XE throughout (p. 9), as Theorem 14 and Proposition 21 state explicitly
--   - reading: the rate R is not quantified → every real R; reason: the statement is made for a given rate R with no range (pp. 39-40)
--   - encoding: CQ state ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x} on a finite alphabet X → blocks ρ x = p_X(x) ρ_{E,x} (each PSD, total trace 1) and the block-diagonal matrix cqOp ρ on X × E; reason: the same objects: p_X(x) = Tr ρ x and ρ_{E,x} = ρ x / p_X(x) recover the paper's data, and every (p_X, {ρ_{E,x}}) gives such blocks
--   - reading: ℓ_{ε_n}(ρ^{⊗n}) = nR, ε(ρ^{⊗n}, nR): output size exp(nR) → output alphabet Fin ⌈exp(nR)⌉ for every n; reason: exp(nR) need not be an integer; ⌈·⌉ changes log|Z_n| by at most log 2 and no exponent (planning reading, BRIEF.json pitfalls)
--   - encoding: −(1/n) log ε_n with liminf/limsup and sup over α → EReal: −((1/n : ℝ) : EReal) * ENNReal.log (ofReal ε_n), Filter.liminf/limsup atTop, ⨆ over the α-interval; reason: −log 0 = +∞ and the suprema may be +∞; the n = 0 term does not affect liminf/limsup
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Corollary 25, p. 39

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Corollary 25** (Error-exponent converse; Regula–Tomamichel, arXiv:2603.04493v5, Corollary 25,
p. 39), corrected at the boundary rate. For any classical–quantum state `ρ_XE` and any rate `R` with
`R ≠ H_min^↓(X|E)_ρ` (154):
`limsup_{n→∞} -(1/n) log ε(ρ_XE^{⊗n}, nR) ≤ sup_{α > 1} (α - 1)(H̃_α^↓(X|E)_ρ - R)`,
where `ε(ρ, nR)` is the best error (153) at output size `|Z_n| = ⌈exp(nR)⌉` (in `EReal`,
`-log 0 = +∞`).

Correction: at `R = H_min^↓(X|E)_ρ` the printed bound can fail (e.g. `X` a uniform bit independent of
a trivial `E`, `R = log 2`: a bijective hash gives `ε(ρ^{⊗n}, nR) = 0`, so the left side is `+∞`, while
every `H̃_α^↓(X|E)_ρ = log 2` makes the right side `0`). For `R < H_min^↓` the right side is `+∞`; for
`R > H_min^↓` the errors are positive and the paper's proof applies. -/
theorem corollary_25 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsCQState ρ) (R : ℝ) (hR : (R : EReal) ≠ HminDown (cqOp ρ)) :
    Filter.limsup (fun n : ℕ => -(((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (optErr (cqPow ρ n) ⌈Real.exp (n * R)⌉₊))) Filter.atTop ≤
      ⨆ α ∈ Set.Ioi (1 : ℝ), ((α - 1 : ℝ) : EReal) * (sandDown α (cqOp ρ) - (R : EReal)) := by sorry

end MeasSmoothPA
