-- Prove2me | Theorems.hex_ef.hex_92.Thm_OneShotDecoupling_lemma_A_4
-- name    : OneShotDecoupling.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:06.916965+00:00
-- url     : https://prove2.me/theorems/ef92a788-03bc-507e-b597-174ed45596a0
-- title:
--   Lemma A.4 — $H^\varepsilon_{\min}(AB|C)_\rho\le H^\varepsilon_{\min}(A|C)_\rho+\log|B|$
-- statement:
--   Let $\varepsilon\ge0$ and $\rho_{ABC}\in\mathcal S_=(\mathcal H_{ABC})$. Then $H^\varepsilon_{\min}(AB|C)_\rho\le H^\varepsilon_{\min}(A|C)_\rho+\log|B|$, with $\rho_{AC}=\operatorname{Tr}_B\rho_{ABC}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma A.4, p. 31

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma A.4**, p. 31, (126). Let `ε ≥ 0` and `ρ_ABC ∈ S_=(H_ABC)`. Then
`H^ε_min(AB|C)_ρ ≤ H^ε_min(A|C)_ρ + log|B|`, where `ρ_AC = Tr_B ρ_ABC`. -/
theorem lemma_A_4 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C]
    (ε : ℝ) (hε : 0 ≤ ε) (ρ : Matrix ((A × B) × C) ((A × B) × C) ℂ)
    (hρ : LeftoverQKD.IsState ρ) :
    LeftoverQKD.smoothHmin ε ρ ≤
      LeftoverQKD.smoothHmin ε
          (Matrix.of fun (p q : A × C) => ∑ b : B, ρ ((p.1, b), p.2) ((q.1, b), q.2)) +
        ((Real.logb 2 (Fintype.card B) : ℝ) : EReal) := by sorry

end OneShotDecoupling
