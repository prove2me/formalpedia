-- Prove2me | Theorems.hex_f4.hex_7f.Thm_APSCounting893_Main_selected_jacobian_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.selected_jacobian_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:14:33.522666+00:00
-- url     : https://prove2.me/theorems/f47f5438-84c9-4c47-8949-e746a61100e1
-- title:
--   Uniform evaluation of the selected-coordinate Jacobian determinant
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, uniform exponential representation heights, and positive rational-node denominators. Let $m(x),v(x)\le|x|$, the radix $B(x)$, integer base $a(x)$, selected coordinate indices, and row-coefficient addresses be computed uniformly in polynomial time on binary inputs.
--
--   There is one oracle $G$, with positive denominators and uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+31093}P,\qquad G(1^{17}x)=F(x).$$
--   For an actual system $H:\mathbb Q^{v(x)}\to\mathbb Q^{m(x)}$ with support exponents below $B(x)>0$, let $s:\{0,\ldots,m(x)-1\}\to\{0,\ldots,v(x)-1\}$ be the coordinate selection computed by the given index machine. If the original coefficient nodes supply all row coefficients in radix-digit order, the designated output represents
--   $$\det\left(\frac{\partial H_i}{\partial X_{s(k)}}(z)\right)_{i,k<m(x)},
--   \qquad z_u=a(x)^{B(x)^u}.$$
--
--   This computes the actual square matrix of selected partial derivatives. In particular it permits the homotopy parameter to be retained as a polynomial variable while the determinant differentiates only in the affine variables. Repeated selected coordinates and the empty-matrix case are included.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), including the actual partial derivatives and determinant of the Jacobian, with Lemma 6.1, printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.selected_jacobian_evaluation_with_retained_oracle
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (m v B a : Word → ℕ)
    (column : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hColumn : ComputableTidilyInPolyTime column (encPair encBits encNat) encNat)
    (hRows : ∀ x,m x ≤ x.length) (hVariables : ∀ x,v x ≤ x.length) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+31093) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 17 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (m x) → MvPolynomial (Fin (v x)) ℚ)
        (s : Fin (m x) → Fin (v x)),
        0 < B x → (∀ k,column (x,k.val)=(s k).val) →
        (∀ i,∀ e∈(H i).support,∀ k,e k < B x) →
        (∀ (i : Fin (m x)) (t : Fin ((B x)^(v x))),
          rationalNodeValue F (coeff (x,(i.val,t.val)))=
            (H i).coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun k : Fin (v x)=>(a x : ℚ)^((B x)^k.val))
            (Matrix.of (fun i k : Fin (m x)=>MvPolynomial.pderiv (s k) (H i))).det := by sorry
