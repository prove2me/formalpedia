-- Prove2me | Theorems.hex_fd.hex_47.Thm_QMAQCMASpecForr_lemma_12_10
-- name    : QMAQCMASpecForr.lemma_12_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:06.544311+00:00
-- url     : https://prove2.me/theorems/fd4730a3-a610-525b-bbe6-0b5bd5def023
-- title:
--   Lemma 12.10 (corrected: M ≥ 1) (p. 64): flat polynomial approximation of exp(−W) on r-condensates
-- statement:
--   Let $W\succeq0$ satisfy (125a)-(125b) with a constant $M\ge1$. For every $\varepsilon>0$ and $r\ge0$ there is a polynomial $\mathrm{Flat}_\varepsilon$ of degree at most $100M\ln(1/\varepsilon)(r+1)$ (the zero polynomial when this bound is negative) with $\|(\exp(-W)-\mathrm{Flat}_\varepsilon(W))\mathrm{Con}_r\|_{op}\le\varepsilon$ (136).
--
--   Differences from the source:
--   - correction: constant M > 0 (Lemma 12.7's predicates) → M >= 1; reason: counterexample for small M: n, l >= 1, W = M * N_exc (N_exc = number of bosons outside the 0-momentum mode, diagonal, PSD, satisfies (125a)-(125b)), M = 10^{-4}, eps = 10^{-10}, r = 1: the degree bound 100 M ln(1/eps)(r+1) ≈ 0.46 forces a constant c, and ||(exp(-W) - c)Con_1|| >= (1 - e^{-M})/2 ≈ 5*10^{-5} > eps. The predicates are monotone in M (a W with constant M has constant max(M, 1)); the proof's degree count (143) assumes M ln(1/eps) large. Excluded cases: 0 < M < 1
--   - reading: 'degree at most 100 M ln(1/eps)(r+1)' → p = 0 or natDegree p <= 100 M ln(1/eps)(r+1); reason: degree in WithBot N: the zero polynomial has degree -infinity
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
-- source:
--   arXiv:2511.09551v2, Lemma 12.10, p. 64

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 12.10 (Flat approximations of exponential functions; corrected: `M ≥ 1`)**
(arXiv:2511.09551v2, p. 64). Let `W ⪰ 0` satisfy (125a)–(125b) with a constant `M ≥ 1`. For every
`ε > 0` and `r ≥ 0` there is a polynomial `Flat_ε` of degree at most `100 M ln(1/ε)(r+1)` (the
zero polynomial when this bound is negative) with `‖(exp(−W) − Flat_ε(W)) · Con_r‖_op ≤ ε` (136). -/
theorem lemma_12_10 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (hpsd : W.PosSemidef) (M : ℝ) (hM : 1 ≤ M) (hW : Pred127 M W) (ε : ℝ) (hε : 0 < ε)
    (r : ℕ) :
    ∃ p : Polynomial ℝ, (p = 0 ∨ (p.natDegree : ℝ) ≤ 100 * M * Real.log (1 / ε) * (r + 1)) ∧
      opNorm ((NormedSpace.exp (-W) - polyOp p W) * Con (r : ℝ)) ≤ ε := by sorry

end QMAQCMASpecForr
