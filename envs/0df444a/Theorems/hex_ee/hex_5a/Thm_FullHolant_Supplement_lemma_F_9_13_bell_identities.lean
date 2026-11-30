-- Prove2me | Theorems.hex_ee.hex_5a.Thm_FullHolant_Supplement_lemma_F_9_13_bell_identities
-- name    : FullHolant.Supplement.lemma_F_9_13_bell_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:09:45.715724+00:00
-- url     : https://prove2.me/theorems/ee5af087-f5b3-5ac0-992e-1af54adba7ac
-- title:
--   Lemma F.9.13 — Bell identities (F.50), (F.52), $XbX = \pm b$, $YXI = Z$, and the pairing facts
-- statement:
--   Let $I, X, Y, Z$ be the ordered Bell signatures of (F.11), viewed as $2\times 2$ matrices indexed by bits:
--   $$I = \begin{pmatrix}1&0\\0&1\end{pmatrix},\quad X = \begin{pmatrix}0&1\\1&0\end{pmatrix},\quad Y = \begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad Z = \begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$
--   Write $B_{ij}$ for $B$ applied to variables $i, j$.
--
--   1. **(F.52).** On all sixteen assignments of four bits,
--   $$Y_{12} \otimes Y_{34} = X_{14} \otimes X_{23} - X_{13} \otimes X_{24}.$$
--   2. **(F.50).** On the EO support $\mathrm{HW}^{=}_4$ (assignments of weight two),
--   $$I_{12} \otimes I_{34} = \tfrac12\bigl(X_{13} \otimes X_{24} + X_{14} \otimes X_{23} - X_{12} \otimes X_{34}\bigr).$$
--   3. **Conjugation by $X$.**
--   $$XIX = I, \qquad XXX = X, \qquad XYX = -Y, \qquad XZX = -Z,$$
--   and $YXI = Z$.
--   4. **Orthogonality.** For the bilinear pairing $\langle A, B\rangle = \sum_x A(x)B(x)$, the binary $I$ is orthogonal to every anti-diagonal binary $H$ (with $H(0,0) = H(1,1) = 0$).
--   5. **Disconnected gadgets.** For binaries $H, G$,
--   $$\langle H \otimes G,\ Y \otimes Y\rangle = \langle H, Y\rangle\,\langle G, Y\rangle.$$
--
--   These identities drive the Reed–Muller Bell reduction $K\text{-Holant}(F, \mathcal B) \le_T K\text{-Holant}(F)$ of (F.49). Items 1–2 evaluate two disjoint $Y$- or $I$-occurrences by $X$ closures. Item 4 kills a single $I$-occurrence. Item 5 evaluates a single $Y$-occurrence using a fixed gadget $G$ with $\kappa = \langle G, Y\rangle \neq 0$. Item 3 records the orientation signs, and $YXI = Z$ supplies the last Bell signature.
--
--   **Formalization Note.** Bits are `Fin 2`. The weight-two condition is $a + b + c + d = 2$ on the bit values.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13: Eq. (F.50) ('(I12 ⊗ I34)|HW= = (X13 ⊗ X24 + X14 ⊗ X23 − X12 ⊗ X34)/2 |HW='), Eq. (F.52) ('Y12 ⊗ Y34 = X14 ⊗ X23 − X13 ⊗ X24' on all sixteen assignments), 'since XbX = ±b', 'XIX = I is orthogonal to every anti-diagonal binary', '⟨H ⊗ G, Y ⊗ Y⟩ = κ⟨H, Y⟩', 'YXI = Z', pp.F-67–F-68 (PDF pp.85–86); Bell signatures (F.11).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Matrix

namespace FullHolant.Supplement

theorem lemma_F_9_13_bell_identities :
    -- (F.52): Y₁₂ ⊗ Y₃₄ = X₁₄ ⊗ X₂₃ − X₁₃ ⊗ X₂₄ on all sixteen assignments
    (∀ a b c d : Fin 2,
      !![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; -1, 0] c d =
        !![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c -
          !![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d) ∧
    -- (F.50): on the EO support (weight two), I₁₂ ⊗ I₃₄ = (X₁₃X₂₄ + X₁₄X₂₃ − X₁₂X₃₄)/2
    (∀ a b c d : Fin 2, a.val + b.val + c.val + d.val = 2 →
      !![(1 : ℂ), 0; 0, 1] a b * !![(1 : ℂ), 0; 0, 1] c d =
        (!![(0 : ℂ), 1; 1, 0] a c * !![(0 : ℂ), 1; 1, 0] b d +
          !![(0 : ℂ), 1; 1, 0] a d * !![(0 : ℂ), 1; 1, 0] b c -
          !![(0 : ℂ), 1; 1, 0] a b * !![(0 : ℂ), 1; 1, 0] c d) / 2) ∧
    -- X b X = ± b for the Bell signatures
    (!![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, 1] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; 1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] = -!![(0 : ℂ), 1; -1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] = -!![(1 : ℂ), 0; 0, -1] ∧
     !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] = !![(1 : ℂ), 0; 0, -1]) ∧
    -- I is orthogonal to every anti-diagonal binary
    (∀ H : Matrix (Fin 2) (Fin 2) ℂ, H 0 0 = 0 → H 1 1 = 0 →
      ∑ x : Fin 2 × Fin 2, !![(1 : ℂ), 0; 0, 1] x.1 x.2 * H x.1 x.2 = 0) ∧
    -- the pairing is multiplicative on disconnected gadgets
    (∀ H G : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
          (H x.1 x.2 * G y.1 y.2) * (!![(0 : ℂ), 1; -1, 0] x.1 x.2 * !![(0 : ℂ), 1; -1, 0] y.1 y.2) =
        (∑ x : Fin 2 × Fin 2, H x.1 x.2 * !![(0 : ℂ), 1; -1, 0] x.1 x.2) *
          (∑ y : Fin 2 × Fin 2, G y.1 y.2 * !![(0 : ℂ), 1; -1, 0] y.1 y.2)) := by sorry

end FullHolant.Supplement
