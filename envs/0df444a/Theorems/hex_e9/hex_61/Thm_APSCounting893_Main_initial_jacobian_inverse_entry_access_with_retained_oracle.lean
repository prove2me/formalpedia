-- Prove2me | Theorems.hex_e9.hex_61.Thm_APSCounting893_Main_initial_jacobian_inverse_entry_access_with_retained_oracle
-- name    : APSCounting893.Main.initial_jacobian_inverse_entry_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:28:47.638865+00:00
-- url     : https://prove2.me/theorems/e961f87a-7f17-5717-b378-27446b40c906
-- title:
--   Uniform access to the actual inverse initial-Jacobian entries
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$, uniform exponential representation heights, and positive rational-node denominators. Let the numerator-node address, factor count $K(x)$, and nonnegative integer factor operands $u(x,q),v(x,q)$ be uniformly polynomial-time computable on binary inputs.
--
--   There is one oracle $G$ with positive denominators and uniform exponential heights such that
--   $$\operatorname{Bits}(G)\in C_{j+26638}P,\qquad G(1^8x)=F(x).$$
--   For the source's actual explicit initial system, let the finite rational sets $A_l$ be pairwise disjoint, choose $r_l\in A_l$, and let $J$ be the actual Jacobian at its selected initial coefficient-vector root. If the original numerator node represents
--   $$[T^i]\prod_{l\ne k}(T-r_l)$$
--   and the native factor list satisfies the explicit denominator identity
--   $$\prod_{q<K(x)}(u(x,q)-v(x,q))=
--   \prod_{l\ne k}(r_k-r_l)
--   \prod_{z\in A_k\setminus\{r_k\}}\prod_l(z-r_l),$$
--   then the designated output node represents exactly
--   $$(J^{-1})_{ik}.$$
--
--   Thus the computation consumes actual numerator coefficient nodes and an explicit native list of integer-difference factors. It computes the product, inversion and quotient; no inverse-Jacobian oracle is an input.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4 (explicit initial root and inverse Jacobian computation), printed pp. 34–35 (PDF pp. 36–37), with Lemmas 3.4–3.6 for inverse Vandermonde data and Lemma 6.1 for the fixed-depth rational simulation, https://arxiv.org/pdf/2602.17904. The numerator and denominator are the proved actual initial-Jacobian entry formula. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.initial_jacobian_inverse_entry_access_with_retained_oracle
    (F N : Word → ℕ) (u v : Word × ℕ → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+26638) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 8 true++x)=F x) ∧
      ∀ (x : Word) {n : ℕ} (A : Fin n → Finset ℚ)
        (hA : ∀ i k,i≠k → Disjoint (A i) (A k))
        (r : Fin n → ℚ) (hr : ∀ i,r i∈A i) (i k : Fin n),
        rationalNodeValue F (source x)=
          (∏ l∈Finset.univ.erase k,(Polynomial.X-Polynomial.C (r l))).coeff i.val →
        (∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ)))=
          (∏ l∈Finset.univ.erase k,(r k-r l))*
            ∏ z∈(A k).erase (r k),∏ l : Fin n,(z-r l) →
        let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>
          MvPolynomial.eval (initialRootCoordinates r)
            (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=J⁻¹ i k := by sorry
