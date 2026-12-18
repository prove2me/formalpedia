-- Prove2me | Theorems.hex_e1.hex_0d.Thm_QChanStein_lemma_5_2
-- name    : QChanStein.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:03.139459+00:00
-- url     : https://prove2.me/theorems/e10de1e0-28f0-56c8-adb8-058bc3b4ff6e
-- title:
--   Lemma 5.2 — lifting positive order to amplitudes: $N\le B+Z$ gives $\sqrt N=X+F$ with $XX^\dagger\le B$, $FF^\dagger\le Z$
-- statement:
--   **Lemma 5.2 (Lifting positive order to amplitudes).** Let $N,B,Z$ be positive semidefinite matrices of the same finite size with $N\le B+Z$. Then there exist (complex, not necessarily Hermitian) matrices $X,F$ such that
--   $$\sqrt N=X+F,\qquad XX^\dagger\le B,\qquad FF^\dagger\le Z\qquad(5.3),$$
--   where $\sqrt N$ is the positive semidefinite square root.
--
--   Differences from the source:
--   - encoding: √N → msqrt N = cfc Real.sqrt N; reason: the positive semidefinite square root
-- source:
--   arXiv:2609.30268v1, Lemma 5.2, p. 12

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Lemma 5.2 (Lifting positive order to amplitudes), arXiv:2609.30268v1, p. 12. If `N, B, Z ≥ 0`
and `N ≤ B + Z`, there exist matrices `X, F` with `√N = X + F`, `XX† ≤ B`, `FF† ≤ Z` (5.3). -/
theorem lemma_5_2 {ι : Type} [Fintype ι] [DecidableEq ι] (N B Z : Matrix ι ι ℂ)
    (hN : N.PosSemidef) (hB : B.PosSemidef) (hZ : Z.PosSemidef) (hle : (B + Z - N).PosSemidef) :
    ∃ X F : Matrix ι ι ℂ, msqrt N = X + F ∧ (B - X * Xᴴ).PosSemidef ∧ (Z - F * Fᴴ).PosSemidef := by sorry

end QChanStein
