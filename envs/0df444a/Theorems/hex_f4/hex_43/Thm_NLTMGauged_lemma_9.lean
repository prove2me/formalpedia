-- Prove2me | Theorems.hex_f4.hex_43.Thm_NLTMGauged_lemma_9
-- name    : NLTMGauged.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:51.487603+00:00
-- url     : https://prove2.me/theorems/f4435963-9a43-5505-be79-65a7becb10af
-- title:
--   Lemma 9 — spectral rank obstruction: a compression unitarily equal to I_K ⊗ B with K ∤ rank P forces ‖P(I−Q)P‖ ≥ 1 − 2a
-- statement:
--   Let $P\ne0$ and $Q$ be orthogonal projectors on a finite-dimensional Hilbert space and $F$ Hermitian with $\|F-P\|_\infty\le a$ for some $0<a<1/2$. Suppose $QFQ|_{\mathrm{Im}\,Q}$ is unitarily equivalent to $I_K\otimes B$ for a Hermitian operator $B$ and a positive integer $K$ that does not divide $\mathrm{rank}\,P$, i.e. there is a unitary $U:\mathbb C^K\otimes\mathbb C^g\to\mathrm{Im}\,Q$ with $U^\dagger(QFQ)U=I_K\otimes B$. Then $\|P(I-Q)P\|_\infty\ge1-2a$.
--
--   Differences from the source:
--   - encoding: QFQ|_{Im Q} unitarily equivalent to I_K ⊗ B (B on some Hilbert space) → an isometry U from ℂ^K ⊗ ℂ^g onto Im Q (U†U = 1, range U = range Q) with U†(QFQ)U = I_K ⊗ B; reason: a unitary onto Im Q is an isometry with that range; finite-dimensional spaces are ℂ^g
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 9, p. 15

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix

namespace NLTMGauged

/-- **Lemma 9** (spectral rank obstruction, arXiv:2609.40220v1, p. 15). Let `P ≠ 0` and `Q` be
orthogonal projectors on a finite-dimensional Hilbert space and `F` Hermitian with
`‖F − P‖_∞ ≤ a`, `0 < a < 1/2`. Suppose `QFQ|_{Im Q}` is unitarily equivalent to `I_K ⊗ B` for a
Hermitian `B` (on `ℂ^g`) and a positive integer `K` not dividing `rank P`, i.e. there is a unitary
`U : ℂ^K ⊗ ℂ^g → Im Q` with `U†(QFQ)U = I_K ⊗ B`. Then `‖P(I − Q)P‖_∞ ≥ 1 − 2a`. -/
theorem lemma_9 {ι : Type} [Fintype ι] [DecidableEq ι] (P Q F : Matrix ι ι ℂ)
    (hP : IsOrthProj P) (hP0 : P ≠ 0) (hQ : IsOrthProj Q) (hF : F.IsHermitian)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) (hFP : opNorm (F - P) ≤ a)
    (K g : ℕ) (hK : 1 ≤ K) (hdiv : ¬ K ∣ P.rank)
    (B : Matrix (Fin g) (Fin g) ℂ) (hB : B.IsHermitian)
    (U : Matrix ι (Fin K × Fin g) ℂ) (hU : Uᴴ * U = 1) (hUr : matRange U = matRange Q)
    (hcomp : Uᴴ * (Q * F * Q) * U = Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B) :
    1 - 2 * a ≤ opNorm (P * (1 - Q) * P) := by sorry

end NLTMGauged
