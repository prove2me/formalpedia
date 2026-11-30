-- Prove2me | Theorems.hex_dd.hex_cc.Thm_APSCounting893_Main_normalized_homotopy_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.normalized_homotopy_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:58:30.062576+00:00
-- url     : https://prove2.me/theorems/ddccb545-e850-5d4b-9339-109a3153ce22
-- title:
--   Uniform evaluation of the actual shifted and scaled homotopy
-- statement:
--   Let a positive rational-node oracle $F$ have bit language at level $j$ and uniform exponential representation heights. Suppose the dimension and addresses of a matrix row, initial-system values, target-system values and a parameter value are uniformly polynomial-time computable.
--
--   There is a single positive rational-node oracle $G$ with uniform exponential representation heights such that
--   $$\operatorname{Bits}(G)\in C_{j+26638}P,\qquad G(1^8x)=F(x).$$
--   Let $U,V$ be actual rational polynomial systems of the prescribed dimension, $r,z$ rational points, $B$ a rational matrix and $t$ a rational parameter. If the addressed input nodes represent $B_{ik}$, $U_k(z+r)$, $V_k(z+r)$ and $t$, the output node equals the actual evaluation
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =\left[B\big((1-t)U(z+r)+tV(z+r)\big)\right]_i.$$
--   Equivalently, it evaluates the polynomial-coefficient system obtained by shifting the homotopy by $r$ and scaling by $B$, with its parameter then specialized to $t$.
--
--   This computes the matrix-vector product in the normalized homotopy construction. Taking $B$ to be the actual inverse initial Jacobian gives the scaling used for the implicit-root coefficient formula.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8, printed p. 36 (PDF p. 38), and Lemma 5.10 proof, printed p. 37 (PDF p. 39), constructing the actual shifted homotopy and multiplying it by the inverse initial Jacobian. https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4. The general scaling matrix and explicit retained counting-level bound are formal implementation details.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.Polynomial.Eval.Defs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.normalized_homotopy_evaluation_with_retained_oracle
    (F n : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word)
    (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits)
    (hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits)
    (hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits)
    (hTime : ComputableTidilyInPolyTime time encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r z : Fin (n x) → ℚ) (B : Matrix (Fin (n x)) (Fin (n x)) ℚ)
        (i : Fin (n x)) (t : ℚ),
        (∀ k : Fin (n x),rationalNodeValue F (inverse (x,k.val))=B i k) →
        (∀ k : Fin (n x),rationalNodeValue F (initial (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (U k)) →
        (∀ k : Fin (n x),rationalNodeValue F (target (x,k.val))=
          MvPolynomial.eval (fun l=>z l+r l) (V k)) →
        rationalNodeValue F (time x)=t →
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (B a b)))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval₂ (Polynomial.evalRingHom t) z (Q i) := by sorry
