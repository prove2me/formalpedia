-- Prove2me | Theorems.hex_f8.hex_7d.Thm_APSCounting893_Main_kronecker_polynomial_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.kronecker_polynomial_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:56:49.555079+00:00
-- url     : https://prove2.me/theorems/f87d909d-fa18-522e-b2b4-1e4938689b99
-- title:
--   Uniform polynomial evaluation at Kronecker points retaining the coefficient oracle
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, a uniform exponential representation-height bound, and positive rational-node denominators. Suppose the dimension $n(x)$, radix $B(x)$, integer base $a(x)$, and coefficient-node address function are computed uniformly in polynomial time on binary inputs.
--
--   There is one oracle $G$ with positive denominators and a uniform exponential height bound such that
--   $$\operatorname{Bits}(G)\in C_{j+17766}P,\qquad G(1^9x)=F(x).$$
--   For every input word $x$ and actual rational polynomial $p$ in $n(x)\le|x|$ variables whose support exponents are all below $B(x)$, suppose the input coefficient nodes provide $[X^e]p$ for the exponent vectors enumerated by radix-$B(x)$ digits. Then the designated output node represents exactly
--   $$p\left(a(x)^{B(x)^0},a(x)^{B(x)^1},\ldots,
--   a(x)^{B(x)^{n(x)-1}}\right).$$
--
--   The Kronecker-point coordinates may have exponentially many bits. The theorem computes their oracle representations using actual finite machines and composes them with a uniform fixed-depth polynomial-evaluation formula; it does not treat those coordinates as explicit polynomial-size inputs.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.3 (Kronecker substitution and uniform multivariate interpolation), printed p. 20 (PDF p. 22), the polynomial evaluation and Jacobian construction in Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), and Lemma 6.1, printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.kronecker_polynomial_evaluation_with_retained_oracle
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17766) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 9 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (n x)=>(a x : ℚ)^((B x)^i.val)) p := by sorry
