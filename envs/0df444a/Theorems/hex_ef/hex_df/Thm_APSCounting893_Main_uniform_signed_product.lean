-- Prove2me | Theorems.hex_ef.hex_df.Thm_APSCounting893_Main_uniform_signed_product
-- name    : APSCounting893.Main.uniform_signed_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:27.731746+00:00
-- url     : https://prove2.me/theorems/efdfb05b-cf2d-5814-853b-5f405f278053
-- title:
--   Uniform products of implicit signed magnitudes
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let $N(x)$, child addresses $\delta(x,i)$, and sign and magnitude addresses $s(u),m(u)$ be computable in ordinary polynomial time on binary encodings. For each child put
--   $$b_i=\operatorname{bit}_0 F(s(\delta(x,i))),\qquad a_i=F(m(\delta(x,i))).$$
--   There is one family $G$, with bit access at level $j+1091$ and another uniform exponential binary-length bound, retaining $F$ and storing
--   $$G(1x)=F(x),\quad G(00x)=M_x=\prod_{i<N(x)}a_i,\quad G(01x)=q_x=\Bigl(\sum_{i<N(x)}b_i\Bigr)\bmod 2.$$
--   These values represent the actual signed product:
--   $$\prod_{i<N(x)}(-1)^{b_i}a_i=(-1)^{q_x}M_x.$$
--   The sign flags are Boolean, interpreted as zero or one in the sum. A sign flag on a zero magnitude does not affect the represented integer. Empty products are one and have parity zero. The common oracle retains all earlier values for subsequent rational arithmetic layers.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, product-gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Signed-magnitude implementation of the integer products in APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_signed_product (F N : Word → ℕ) (child : Word × ℕ → Word)
    (sign magnitude : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+1091) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::false::x)=∏ i : Fin (N x),F (magnitude (child (x,i.val)))) ∧
      (∀ x,G (false::true::x)=(∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then 1 else 0)%2) ∧
      (∀ x,(∏ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℤ) else (F (magnitude (child (x,i.val))) : ℤ))=
        (-1 : ℤ)^(G (false::true::x))*(G (false::false::x) : ℤ)) := by sorry
