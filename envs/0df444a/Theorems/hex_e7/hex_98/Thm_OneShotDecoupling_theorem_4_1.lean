-- Prove2me | Theorems.hex_e7.hex_98.Thm_OneShotDecoupling_theorem_4_1
-- name    : OneShotDecoupling.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:36.337287+00:00
-- url     : https://prove2.me/theorems/e79884de-df2d-5c6a-95e2-2eff79a6c0e6
-- title:
--   Theorem 4.1 (Decoupling Converse) — $H^{2\sqrt{6\varepsilon''+2\varepsilon}+2\sqrt{\varepsilon'}+\varepsilon''}_{\min}(A|E)_\rho+H^{\varepsilon''}_{\max}(A|B)_\omega\ge-\log\frac1{\varepsilon'}$
-- statement:
--   Let $\rho_{AE}\in\mathcal S_=(\mathcal H_{AE})$, $\mathcal T_{A\to B}$ a TPCPM, and suppose $\|\mathcal T_{A\to B}(\rho_{AE})-\mathcal T_{A\to B}(\rho_A)\otimes\rho_E\|_1\le\varepsilon$ (55). Then for any $\varepsilon',\varepsilon''>0$,
--   $$H^{2\sqrt{6\varepsilon''+2\varepsilon}+2\sqrt{\varepsilon'}+\varepsilon''}_{\min}(A|E)_\rho+H^{\varepsilon''}_{\max}(A|B)_\omega\ge-\log\frac1{\varepsilon'},\qquad(56)$$
--   where $\omega_{AB}=\mathcal T_{A'\to B}(\rho_{AA'})$ with $\rho_{AA'}\in\mathcal S_=(\mathcal H_{AA'})$ a purification of $\rho_A$ and $\mathcal H_{A'}\cong\mathcal H_A$. The statement holds for every such purification.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - reading: "ρ_AA' a purification of ρ_A", T acting on A' → every pure ρ_AA' = |ψ⟩⟨ψ| on A × A whose marginal on the second factor A' is ρ_A; ω = (id_A ⊗ T)(ρ_AA'); reason: T_{A'→B} acts on the system that carries ρ_A, and A is the purifying system: the proof (p. 18) relates ω_AB to W(ρ_AER) by an isometry V_{A→ER}, and the remark ω_AB = |A|(√ρ_A)^T J(T)(√ρ_A)^T (p. 17) has A'-marginal ρ_A; all such purifications differ by a unitary on A, which leaves H^{ε''}_max(A|B) unchanged (Lemma 2.6)
--   - encoding: H^δ_min(A|E)_ρ + H^{ε''}_max(A|B) ≥ −log(1/ε') (56) → −log(1/ε') − H^{ε''}_max ≤ H^δ_min in EReal; reason: identical whenever the printed sum is defined; for ε'' ≥ 1 the ball contains 0, so H^{ε''}_max = −∞ and H^δ_min = +∞ (δ ≥ ε''), the printed sum is +∞ + (−∞) and EReal's ⊥ + ⊤ = ⊥ would make a literal sum false; the subtraction form holds there, as the paper intends
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Theorem 4.1, p. 16

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Theorem 4.1** (Decoupling Converse), p. 16, (55)–(56). Let `ρ_AE ∈ S_=(H_AE)`, `T_{A→B}` a
TPCPM, and suppose `‖T_{A→B}(ρ_AE) − T_{A→B}(ρ_A) ⊗ ρ_E‖₁ ≤ ε`. Then for any `ε', ε'' > 0`,
`H^{2√(6ε''+2ε)+2√ε'+ε''}_min(A|E)_ρ + H^{ε''}_max(A|B)_ω ≥ −log(1/ε')`, where `ω_AB = T_{A'→B}(ρ_AA')`
for a purification `ρ_AA' = |ψ⟩⟨ψ|` of `ρ_A` (`H_A' ≅ H_A`; `A'` carries `ρ_A`, `T` acts on `A'`).
Written as `−log(1/ε') − H^{ε''}_max ≤ H^δ_min`, which is the printed inequality whenever the sum is
defined and holds when `ε'' ≥ 1` (`+∞ + (−∞)`). -/
theorem theorem_4_1 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsTPCPM T) (ε : ℝ)
    (hdec : WildeQIT.traceNorm (applyFirst T ρ -
      T (QFairEx.ptraceRight ρ) ⊗ₖ QFairEx.ptraceLeft ρ) ≤ ε)
    (ε' ε'' : ℝ) (hε' : 0 < ε') (hε'' : 0 < ε'')
    (ψ : A × A → ℂ) (hψ : QFairEx.ptraceLeft (proj ψ) = QFairEx.ptraceRight ρ) :
    ((-Real.logb 2 (1 / ε') : ℝ) : EReal) - smoothHmax ε'' (applySecond T (proj ψ))
      ≤ LeftoverQKD.smoothHmin (2 * Real.sqrt (6 * ε'' + 2 * ε) + 2 * Real.sqrt ε' + ε'') ρ := by sorry

end OneShotDecoupling
