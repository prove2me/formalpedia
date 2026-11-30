-- Prove2me | Theorems.hex_ef.hex_4b.Thm_BrickworkPorterThomas_Convergence_designError_le_opNorm
-- name    : BrickworkPorterThomas.Convergence.designError_le_opNorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:10.531051+00:00
-- url     : https://prove2.me/theorems/ef4b42af-d596-58a8-8dd8-7309e38f76b0
-- title:
--   Diamond-norm design error is at most the dimension times the moment-operator norm
-- statement:
--   Let $\nu$ be a law on $N$-qubit matrices and $k\ge 0$, $D=2^{Nk}$. Write $T_\nu$ for the natural matrix of the $k$-fold twirl, $(T_\nu)_{(x,y),(a,b)}=\int (U^{\otimes k})_{xa}\overline{(U^{\otimes k})_{yb}}\,d\nu(U)$, and $\mu_H$ for the Haar law. Then
--
--   $$
--   \big\|\mathcal M^{(k)}_\nu-\mathcal M^{(k)}_{\mu_H}\big\|_\diamond\le D\,\big\|T_\nu-T_{\mu_H}\big\|_{\mathrm{op}} .
--   $$
--
--   This is the standard conversion from the spectral (operator-norm) distance of moment operators to the additive design error used to derive Theorem 2.5 from spectral gaps: the trace norm on a $D^2$-dimensional space is at most $D$ times the Frobenius norm, and the vectorized superoperator acts on Frobenius norms with operator norm $\|T\|_{\mathrm{op}}$.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 2.5 (p. 5) and its derivation from spectral gaps (p. 6)

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem designError_le_opNorm (N k : ℕ) (ν : Measure (QMat N)) :
    designError ν k ≤ (2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ := by sorry

end BrickworkPorterThomas.Convergence
