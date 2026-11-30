-- Prove2me | Theorems.hex_df.hex_ac.Thm_APSCounting893_Main_characteristic_free_valuative_aps
-- name    : APSCounting893.Main.characteristic_free_valuative_aps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:39:58.723688+00:00
-- url     : https://prove2.me/theorems/dfac75c1-a2da-5c1b-8b8c-e1872c6ea664
-- title:
--   The APS valuation and annihilator criterion in arbitrary characteristic
-- statement:
--   Let K be an algebraically closed field of arbitrary characteristic, let F:K^n to K^m be a polynomial map, and let D be any extended t-adic valuation/residue model on the actual field $\Omega=\overline{K((t))}$, normalized on K((t)) and fixing coefficient constants. Write Y for the Zariski closure of the image of F, and write Ann(F) for its polynomial substitution kernel. Then
--   $$
--   \left(\exists x\in\Omega^n\ \forall j,\ v_D(F_j(x))>0\right)
--   \iff 0\in Y
--   \iff \left(\forall P\in\operatorname{Ann}(F),\ P(0)=0\right).
--   $$
--   Input coordinates may have negative valuation, and the valuation of zero is positive infinity. The witness field is the actual algebraic closure of the Laurent-series field; no finite Puiseux ramification assumption or separability condition is imposed.
--
--   This is the characteristic-unrestricted valuation criterion used by the finite-field extension of APS. The given residue model retains its explicit coefficient embedding and surjective residue homomorphism.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.11, equation (3.1), printed p. 13; Remark 6.7, printed p. 27, its replacement of Puiseux witnesses by elements of the actual algebraic closure of K((t)), curve normalization and residue specialization in arbitrary characteristic. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is precisely the arbitrary-characteristic extension of the valuation/closure/annihilator equivalence.

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_valuative_aps
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (n m : ℕ) (F : PolynomialMap K n m) :
    ((∃ x : Fin n → AlgebraicLaurentField K,
      ∀ j,0<D.valuation (MvPolynomial.eval₂
        (LaurentValuationData.constantEmbedding K) x (F j))) ↔
        (0 : Affine K m)∈imageClosure F) ∧
      ((0 : Affine K m)∈imageClosure F ↔
        ∀ p : Polynomials K m,MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
          MvPolynomial.eval (0 : Affine K m) p=0) := by sorry
