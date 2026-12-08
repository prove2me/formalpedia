-- Prove2me | Theorems.hex_de.hex_ae.Thm_QDriftCompiler_eq_A4
-- name    : QDriftCompiler.eq_A4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:20.567107+00:00
-- url     : https://prove2.me/theorems/deae0323-7130-5b78-a291-505eb103e038
-- title:
--   Eq. (A4) — expectation values differ by at most $2\|M\|d_\diamond$ (corrected: $\|M\|\le1$ for projections, $=1$ when $M\ne0$)
-- statement:
--   For linear maps $\mathcal E,\mathcal N$ on operators on $\mathbb C^d$, every state $\sigma$ and every operator $M$:
--
--   $$|\mathrm{Tr}[M\mathcal E(\sigma)]-\mathrm{Tr}[M\mathcal N(\sigma)]|\le2\|M\|\,d_{tr}(\mathcal E(\sigma),\mathcal N(\sigma))\le2\|M\|\,d_\diamond(\mathcal E,\mathcal N).$$
--
--   If $M$ is an orthogonal projection ($M^\dagger=M=M^2$) then $\|M\|\le1$, $\|M\|=1$ when $M\ne0$, and the outcome probabilities differ by at most $2d_\diamond(\mathcal E,\mathcal N)$.
--
--   Differences from the source:
--   - generalization: channels E and N → any ℂ-linear maps E, N; reason: the chain uses only Hölder's inequality and (A3), valid for every linear map; channels are a special case
--   - correction: 'If M is a projection … then ‖M‖ = 1' → ‖M‖ ≤ 1 for every orthogonal projection, and ‖M‖ = 1 when M ≠ 0; reason: the zero projection has ‖0‖ = 0 (counterexample M = 0); the conclusion that probabilities differ by at most 2ε only needs ‖M‖ ≤ 1
--   - reading: 'M is a projection so that this represents a probability' → M Hermitian and idempotent (orthogonal projection); reason: a measurement outcome probability Tr[Mρ] is given by an orthogonal projector
--   - encoding: |Tr[ME(σ)] − Tr[MN(σ)]| → the complex modulus ‖·‖ of the difference of traces; reason: for non-Hermitian M the traces are complex; the modulus is the source's absolute value
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
-- source:
--   arXiv:1811.08017v2, Eq. (A4) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (A4) (p. 6): for linear maps `E, N`, every state `σ` and every
operator `M`, `|Tr[M E(σ)] − Tr[M N(σ)]| ≤ 2‖M‖ d_tr(E(σ), N(σ)) ≤ 2‖M‖ d⋄(E, N)`; for an
orthogonal projection `M`, `‖M‖ ≤ 1` (`= 1` when `M ≠ 0`), so outcome probabilities differ by at
most `2 d⋄(E, N)`. -/
theorem eq_A4 {d : ℕ} (E N : SuperOp d) (σ : Op d) (hσ : IsDensity σ) (M : Op d) :
    ‖(M * E σ).trace - (M * N σ).trace‖ ≤ 2 * opNorm M * traceDist (E σ) (N σ) ∧
    ENNReal.ofReal (2 * opNorm M * traceDist (E σ) (N σ)) ≤
      ENNReal.ofReal (2 * opNorm M) * diamondDist E N ∧
    (Mᴴ = M → M * M = M →
      opNorm M ≤ 1 ∧ (M ≠ 0 → opNorm M = 1) ∧
      ENNReal.ofReal ‖(M * E σ).trace - (M * N σ).trace‖ ≤ 2 * diamondDist E N) := by sorry

end QDriftCompiler
