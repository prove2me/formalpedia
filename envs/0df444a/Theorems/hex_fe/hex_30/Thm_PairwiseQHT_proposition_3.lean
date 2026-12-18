-- Prove2me | Theorems.hex_fe.hex_30.Thm_PairwiseQHT_proposition_3
-- name    : PairwiseQHT.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:13.87872+00:00
-- url     : https://prove2.me/theorems/fe30e850-1d02-54c3-b6af-46357beb4660
-- title:
--   Proposition 3 — ⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩ ≤ Err★(X, Y)
-- statement:
--   Let $X,Y\ge0$ be operators on a finite-dimensional complex Hilbert space. Then
--   $$\langle X^{1/2}Y^{1/2},\ (L_X+R_Y)^{-1}(X^{1/2}Y^{1/2})\rangle\ \le\ \mathrm{Err}^\star(X,Y),$$
--   where $(L_X+R_Y)(Z)=XZ+ZY$, its inverse is taken on its range (Moore–Penrose), and $\mathrm{Err}^\star(X,Y)=\min_{0\le\Pi\le\mathbb 1}\operatorname{Tr}X(\mathbb 1-\Pi)+\operatorname{Tr}Y\Pi$ is the (unnormalized) optimal binary error.
--
--   Differences from the source:
--   - reading: (L_X + R_Y)^{-1} → the Moore–Penrose inverse pinv (sylv X Y); reason: L_X + R_Y has eigenvalue x_i + y_j on |x_i⟩⟨y_j|, zero only when x_i = y_j = 0, where X^{1/2}Y^{1/2} has no component; every generalized inverse gives the same value, the proof's (TT†)^{-1} is the same pseudo-inverse, and no hypothesis is added
--   - reading: X, Y ≥ 0 (no dimension stated) → a finite-dimensional complex Hilbert space; reason: the superoperator inverse and the proof are finite-dimensional, as for Proposition 2
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: Err★ := min over POVMs (Eq. (2)), Err★(X, Y) := min over tests 0 ≤ Π ≤ 1 (Eq. (1)) → errOpt = infimum over POVMs (Σ M_i = 1, M_i ≥ 0); errBin X Y = errOpt ![X, Y]; reason: the minimum is attained, so the value is the same; Eq. (1) is the N = 2 case of Eq. (2) with the POVM {1 − Π, Π}
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Proposition 3, p. 4

import Mathlib
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 3 (link to binary errors), p. 4: for positive
`X, Y` on a finite-dimensional complex Hilbert space,
`⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩ ≤ Err★(X, Y)`, the inverse taken on the
range (Moore–Penrose). -/
theorem proposition_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    harm X Y ≤ errBin X Y := by sorry
