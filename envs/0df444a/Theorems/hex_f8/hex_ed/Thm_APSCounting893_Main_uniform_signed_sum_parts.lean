-- Prove2me | Theorems.hex_f8.hex_ed.Thm_APSCounting893_Main_uniform_signed_sum_parts
-- name    : APSCounting893.Main.uniform_signed_sum_parts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:55:02.350973+00:00
-- url     : https://prove2.me/theorems/f8ed2d2b-dfb0-5d12-9c59-3cedeb755908
-- title:
--   Uniform positive and negative parts of implicit signed sums
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let the child count $N(x)$, child addresses $\delta(x,i)$, and sign and magnitude addresses $s(u),m(u)$ be computable in ordinary polynomial time on binary encodings. Put
--   $$b_i=\operatorname{bit}_0F(s(\delta(x,i))),\qquad a_i=F(m(\delta(x,i))).$$
--   There is a family $G$, with bit access at level $j+35$ and another uniform exponential binary-length bound, retaining $F$ and storing
--   $$G(1x)=F(x),\quad G(00x)=P_x=\sum_{i<N(x),\ b_i=0}a_i,\quad G(01x)=Q_x=\sum_{i<N(x),\ b_i=1}a_i.$$
--   The stored values give the full signed sum:
--   $$\sum_{i<N(x)}(-1)^{b_i}a_i=P_x-Q_x.$$
--   The last subtraction is in the integers. Empty sums are zero. The positive and negative parts provide a uniform interface for the subsequent magnitude and sign computations used by rational arithmetic gates.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, addition-gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Positive/negative split of the signed integer additions used for APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_signed_sum_parts (F N : Word → ℕ) (child : Word × ℕ → Word)
    (sign magnitude : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+35) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::false::x)=∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then 0 else F (magnitude (child (x,i.val)))) ∧
      (∀ x,G (false::true::x)=∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then F (magnitude (child (x,i.val))) else 0) ∧
      (∀ x,(∑ i : Fin (N x),if (F (sign (child (x,i.val)))).testBit 0 then
          -(F (magnitude (child (x,i.val))) : ℤ) else (F (magnitude (child (x,i.val))) : ℤ))=
        (G (false::false::x) : ℤ)-(G (false::true::x) : ℤ)) := by sorry
