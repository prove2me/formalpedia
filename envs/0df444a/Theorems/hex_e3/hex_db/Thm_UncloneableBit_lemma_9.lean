-- Prove2me | Theorems.hex_e3.hex_db.Thm_UncloneableBit_lemma_9
-- name    : UncloneableBit.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:10.458478+00:00
-- url     : https://prove2.me/theorems/e3dbb9c3-72e2-52b0-9f34-91957a9a3557
-- title:
--   Lemma 9: $|\|H\|_f-\|e^{iH}-I\|_f|\le\frac{\pi^2}{16}\sqrt d\,\varepsilon^2$ for $-\pi I\le H\le\pi I$
-- statement:
--   For every $d\ge1$, every Hermitian $H\in M_d$ with $-\pi I\le H\le\pi I$ and every $\varepsilon$ with $\|e^{iH}-I\|_f\le\varepsilon$: $\big|\|H\|_f-\|e^{iH}-I\|_f\big|\le\frac{\pi^2}{16}\sqrt d\,\varepsilon^2$ (normalized Frobenius norm; $e^{iH}$ the matrix exponential).
--
--   Differences from the source:
--   - encoding: H Hermitian with −πI ≤ H ≤ πI → H + πI and πI − H positive semidefinite; reason: the Loewner order; positive semidefinite matrices are Hermitian, so H + πI ⪰ 0 already makes H Hermitian
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 9, p. 9

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 9, arXiv:2603.08916v2, p. 9: let `H ∈ M_d` be Hermitian with `−πI ≤ H ≤ πI` and
`‖e^{iH} − I‖_f ≤ ε`. Then `|‖H‖_f − ‖e^{iH} − I‖_f| ≤ (π²/16)√d ε²` (normalized Frobenius
norm; `e^{iH}` the matrix exponential). Hermiticity of `H` is part of `H + πI ⪰ 0`. -/
theorem lemma_9 (d : ℕ) (hd : 1 ≤ d) (H : Matrix (Fin d) (Fin d) ℂ)
    (hlow : (H + (Real.pi : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hup : ((Real.pi : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef) (ε : ℝ)
    (hε : frobN (NormedSpace.exp (Complex.I • H) - 1) ≤ ε) :
    |frobN H - frobN (NormedSpace.exp (Complex.I • H) - 1)| ≤
      Real.pi ^ 2 / 16 * Real.sqrt d * ε ^ 2 := by sorry

end UncloneableBit
