-- Prove2me | Theorems.hex_e4.hex_53.Thm_QMAQCMASpecForr_lemma_13_7
-- name    : QMAQCMASpecForr.lemma_13_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:19.204483+00:00
-- url     : https://prove2.me/theorems/e453fda1-2c1c-58f6-b771-536159fe27d6
-- title:
--   Lemma 13.7 (p. 78): exp(−κ Con_R G̃²_y Con_R) rarely increases the number of odd modes by d
-- statement:
--   For $y\ne0^n$, $0\le\kappa\le1$, $R\le\ell^{1/10}/2$ and $1\le d\le R$: $\big\|\sum_{o=0}^R\mathrm{QE}_{\ge o+d}\exp(-\kappa\,\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R)\mathrm{QE}_o\big\|_{op}\le(2R^5/\sqrt\ell)^{d/4}$ (199).
--
--   Differences from the source:
--   - reading: y unrestricted, kappa <= 1 → y != 0^n and 0 <= kappa <= 1; reason: the proof uses Corollary 13.4 (y != 0^n), and Lemma 13.9 states y != 0^n; kappa is the positive constant 1/10 and the proof uses ||exp(-tA)|| <= 1 for t >= 0
--   - reading: o in [R] → o in {0, …, R}; reason: as in Lemma 13.3
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 13.7, p. 78

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 13.7** (arXiv:2511.09551v2, p. 78). For `y ≠ 0^n`, `0 ≤ κ ≤ 1`, `R ≤ ℓ^{1/10}/2` and
`1 ≤ d ≤ R`,
`‖∑_{o=0}^{R} QE_{≥o+d} · exp(−κ(Con_R · G̃²_y · Con_R)) · QE_o‖_op ≤ (2R⁵/√ℓ)^{d/4}` (199). -/
theorem lemma_13_7 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (y : Cube n) (hy : y ≠ zeroC n)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (R : ℕ) (hR : (R : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) / 2)
    (d : ℕ) (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    opNorm (∑ o ∈ Finset.range (R + 1),
        QEge (ℓ := ℓ) (o + d) * NormedSpace.exp (-((κ : ℂ) • (Con (R : ℝ) * Gt2 y * Con (R : ℝ)))) *
          QE (o : ℝ)) ≤
      (2 * (R : ℝ) ^ 5 / Real.sqrt ℓ) ^ ((d : ℝ) / 4) := by sorry

end QMAQCMASpecForr
