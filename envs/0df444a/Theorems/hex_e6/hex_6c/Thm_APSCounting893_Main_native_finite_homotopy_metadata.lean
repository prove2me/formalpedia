-- Prove2me | Theorems.hex_e6.hex_6c.Thm_APSCounting893_Main_native_finite_homotopy_metadata
-- name    : APSCounting893.Main.native_finite_homotopy_metadata
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:15:45.415763+00:00
-- url     : https://prove2.me/theorems/e66c0c0c-1948-5b46-9a1a-e395b9e593af
-- title:
--   Native tuple counts, suffix powers and a finite-product interpolation bound
-- statement:
--   Suppose the outer dimension $N$, factor-degree bound $K$ and individual degrees $d_i$ are ordinary polynomial-time functions of binary words.
--
--   There are ordinary polynomial-time machines for tuple counts $c_j$, suffix multiplicities $s_j$, base exponent $b$, total degree product $D$ and interpolation bound $E$. On inputs with $N+1\le|x|$, they satisfy
--   $$D=\prod_{i=0}^N d_i,\qquad b=\prod_{i=1}^N d_i,$$
--   $$c_j=\prod_{i=0}^j d_i\quad(0\le j<N),\qquad
--   s_j=\prod_{i=j+2}^N d_i.$$
--   Their output bound satisfies, on every input,
--   $$E=D+ND^2K.$$
--
--   These are the actual finite counts, powers and degree estimate used by the homotopy product and its coefficient-interpolation grid. Their total implementations cap internal loop lengths on arbitrary encodings; the cap is inactive under the stated dimension bound.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42), computing the tuple counts and suffix-degree powers from binary degree data and interpolating the finite homotopy product. The explicit bound E follows from the degree estimate for the same product; the prefix degree data are used in Lemmas 5.2 and 5.4 as well. https://arxiv.org/pdf/2602.17904. Supplies native loop bounds for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_finite_homotopy_metadata
    (N K : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count suffix : Word × ℕ → ℕ) (base D E : Word → ℕ),
      ComputableTidilyInPolyTime count (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime base encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime E encBits encNat ∧
      (∀ x,E x=D x+N x*((D x)^2*K x)) ∧
      ∀ x,N x+1 ≤ x.length →
        D x=(∏ i : Fin (N x+1),degree (x,i.val)) ∧
        base x=(∏ k∈Finset.range (N x),degree (x,k+1)) ∧
        (∀ j,j < N x → count (x,j)=(∏ i : Fin (j+1),degree (x,i.val))) ∧
        ∀ j,suffix (x,j)=∏ k∈Finset.Ico (j+2) (N x+1),degree (x,k) := by sorry
