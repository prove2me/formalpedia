-- Prove2me | Theorems.hex_f5.hex_ca.Thm_FullHolant_Supplement_lemma_F_2_5_binary_rank_one
-- name    : FullHolant.Supplement.lemma_F_2_5_binary_rank_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:56:10.276063+00:00
-- url     : https://prove2.me/theorems/f5cab712-5a0d-4b9d-a417-23c641eb394a
-- title:
--   §F.2.5 — a nonzero binary is singular iff it is a tensor product $u\otimes v$ iff it has matrix rank one
-- statement:
--   Let $B$ be a nonzero binary signature, viewed as a $2 \times 2$ complex matrix $B = (B(a,b))_{a,b \in \{0,1\}}$. Then the following are equivalent:
--
--   1. $B$ is singular, $\det B = 0$;
--   2. $B$ is a tensor product of two nonzero unary signatures: there are nonzero $u, v \in \mathbb C^2$ with
--   $$B(a,b) = u(a)\, v(b) \qquad \text{for all } a, b \in \{0,1\};$$
--   3. $B$ has matrix rank one.
--
--   This is the two-factor case of the rank-one convention of §F.2.5: a nonzero binary is rank one exactly when it splits as $u \otimes v$. The equivalence of 1 and 2 is the form used in the binary interpolation lemma (Lemma F.4.6), where a singular binary $B = u \otimes v$ supplies the unaries $u$ and $v$ by factor extraction.
--
--   **Formalization Note.** Binaries are `Matrix Bool Bool ℂ`, and $u \otimes v$ is `Matrix.vecMulVec u v`. Item 3 uses Mathlib's `Matrix.rank`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.2.5 ('A nonzero tensor has rank one when it is a product of one vector on each of its specified factors. For two factors this is matrix rank one'), p.F-7 (PDF p.25); used in Lemma F.4.6(1) ('If B = u ⊗ v is singular, where u, v ≠ 0'), p.F-16.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_2_5_binary_rank_one (B : Matrix Bool Bool ℂ) (hB : B ≠ 0) :
    (B.det = 0 ↔ ∃ u v : Bool → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ B = Matrix.vecMulVec u v) ∧
    (B.det = 0 ↔ B.rank = 1) := by sorry

end FullHolant.Supplement
