-- Prove2me | Theorems.hex_ec.hex_1b.Thm_APSCounting893_Main_normalized_perturbation_affine_residues
-- name    : APSCounting893.Main.normalized_perturbation_affine_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:43:14.999714+00:00
-- url     : https://prove2.me/theorems/ec1bc562-d57d-589a-8705-e27a6eed5ef2
-- title:
--   Exact affine residue coverage of monomial perturbations
-- statement:
--   Let $K$ be algebraically closed and let $f_1,\ldots,f_n\in K[x_1,\ldots,x_n]$ have a finite common zero set. Fix the specified valuation and residue model on the actual field $E=\overline{K((t))}$, and choose nonnegative integer exponents $d_i$.
--
--   Let $S\subset E^n$ be the actual finite solution set of
--   $$
--   f_i(x)+tx_i^{d_i}=0\qquad(1\le i\le n).
--   $$
--   For every $x\in S$, choose an integral representative $Q_x\in\mathcal O_E^{n+1}$ of the projective point $[1:x]$, with at least one coordinate equal to one.
--
--   Then
--   $$
--   \left\{
--   \left(\frac{\operatorname{res}(Q_{x,j})}{\operatorname{res}(Q_{x,0})}\right)_{j=1}^n:
--   x\in S,\ \operatorname{res}(Q_{x,0})\ne0
--   \right\}
--   =
--   \left\{z\in K^n:f_i(z)=0\text{ for all }i\right\}.
--   $$
--
--   Thus the affine residues of normalized generic perturbed solutions cover exactly the original finite affine zero set. The equality holds in arbitrary characteristic, and permits other generic solutions to specialize at infinity.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.5 and Lemma 4.6, printed p. 25 (PDF p. 27), https://arxiv.org/abs/2602.17904. The affine residue identification is used in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 5.2 and the proof of Theorem 5.3, printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates both directions of affine residue coverage for a finite original zero set.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.normalized_perturbation_affine_residues
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hfinite : {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0}.Finite)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i,
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
        D.parameter.val * x i ^ d i = 0})
    (Q : (Fin n → AlgebraicLaurentField K) → Fin (n+1) → D.ring)
    (hUnit : ∀ x, ∃ j, Q x j = 1)
    (hQ : ∀ x, ∃ b : AlgebraicLaurentField K, b ≠ 0 ∧
      ∀ j, (Q x j).val = b * ((Fin.cons 1 x : Fin (n+1) → AlgebraicLaurentField K) j)) :
    {z : Fin n → K | ∃ x ∈ S, D.residue (Q x 0) ≠ 0 ∧
      z = fun j => D.residue (Q x j.succ) / D.residue (Q x 0)} =
      {z : Fin n → K | ∀ i, MvPolynomial.eval z (f i) = 0} := by sorry
