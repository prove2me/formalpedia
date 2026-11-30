-- Prove2me | Theorems.hex_e0.hex_b2.Thm_APSCounting893_Main_independent_grid_implicit_root_numerator_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.independent_grid_implicit_root_numerator_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:27:58.404805+00:00
-- url     : https://prove2.me/theorems/e0b257cb-64fc-553a-b0c8-32a7768fa48b
-- title:
--   Independent coefficient and interpolation bounds for the implicit numerator
-- statement:
--   Let $F$ be a positive rational-node oracle whose natural-number bit language lies at counting level $j$, with uniform exponential representation heights. Native polynomial-time functions provide the affine dimension $n$, box bound $B$, independent Kronecker radix $W$, evaluation base $a$, selected component index $I$, exponent vector $b$ and addresses of boxed polynomial coefficients.
--
--   There is one positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+79948}P,\qquad G(1^{41}x)=F(x).$$
--   Let $P_0,\ldots,P_{n-1}\in\mathbb Q[Z_0,\ldots,Z_n]$ have every support exponent below $B$. Assume $n+1\le|x|$, $B>0$, and the original coefficient packets agree with all actual coefficients on this box. For $I(x)=i$, define
--   $$\Delta=\det\left(\frac{\partial P_k}{\partial Z_{l+1}}\right)_{k,l<n},\qquad
--   R=Z_{i+1}\prod_{k<n}(P_k-Z_{k+1})^{b_k}\Delta.$$
--   Then the designated output is exactly
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =R\left(\left(a^{W^l}\right)_{0\le l\le n}\right).$$
--
--   The coefficient box remains $B$ while the evaluation point uses the independent radix $W$. All polynomial values, partial derivatives, the determinant and coordinate powers are computed from the original coefficient oracle. This supplies actual evaluation data for interpolation of the implicit-root numerator, with the parameter in coordinate zero and differentiation only in affine coordinates.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.9, printed p. 36 (PDF p. 38), for the actual numerator; Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), for the actual selected Jacobian; Lemma 5.11 proof, printed pp. 38–39 (PDF pp. 40–41), for constructing and interpolating the numerator. Kronecker evaluation is Lemma 3.3, printed p. 20 (PDF p. 22). https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained dictionary implement this construction for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.independent_grid_implicit_root_numerator_evaluation_with_retained_oracle
    (F n B W a I : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+79948) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 41 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → 0 < B x → I x=i.val →
        (∀ k,∀ e∈(P k).support,∀ l,e l < B x) →
        (∀ (k : Fin (n x)) (t : Fin ((B x)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(B x)^l.val%B x))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun l : Fin (n x+1)=>(a x : ℚ)^((W x)^l.val)) R := by sorry
