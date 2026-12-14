-- Prove2me | Theorems.hex_e7.hex_78.Thm_QDriftCompiler_eq_A3
-- name    : QDriftCompiler.eq_A3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:20.58912+00:00
-- url     : https://prove2.me/theorems/e778d7f8-4bcc-5526-b435-fc15d9d27004
-- title:
--   Eq. (A3) — $d_{tr}(\mathcal E(\sigma),\mathcal N(\sigma))\le d_\diamond(\mathcal E,\mathcal N)$
-- statement:
--   For linear maps $\mathcal E,\mathcal N$ on operators on $\mathbb C^d$ and every state $\sigma$: $d_{tr}(\mathcal E(\sigma),\mathcal N(\sigma))=\frac12\|\mathcal E(\sigma)-\mathcal N(\sigma)\|_1\le d_\diamond(\mathcal E,\mathcal N)$, with $d_\diamond$ as in (A1)-(A2) (ancilla of dimension $d$, supremum over all $X$ with $\|X\|_1=1$).
--
--   Differences from the source:
--   - generalization: channels E and N → any ℂ-linear maps E, N; reason: the bound follows from the definition (take X = σ ⊗ |0⟩⟨0|) for every linear map; channels are a special case
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
-- source:
--   arXiv:1811.08017v2, Eq. (A3) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (A3) (p. 6): for linear maps `E, N` on operators on `ℂ^d` and every
state `σ`, `d_tr(E(σ), N(σ)) = ½‖E(σ) − N(σ)‖₁ ≤ d⋄(E, N)`. -/
theorem eq_A3 {d : ℕ} (E N : SuperOp d) (σ : Op d) (hσ : IsDensity σ) :
    ENNReal.ofReal (traceDist (E σ) (N σ)) ≤ diamondDist E N := by sorry

end QDriftCompiler
