-- Prove2me | Theorems.hex_e5.hex_18.Thm_APSCounting893_Main_uniform_modular_subtraction
-- name    : APSCounting893.Main.uniform_modular_subtraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:16.963946+00:00
-- url     : https://prove2.me/theorems/e518c587-f5d0-5a02-bdca-b3dc6348b8dc
-- title:
--   Bit access for bounded subtraction of implicit integers
-- statement:
--   Let $F$ be a natural-valued family with bit access at counting level $j$. Let $\lambda(x)$, $\rho(x)$ and the binary representation of a width $w(x)$ be computable in ordinary polynomial time. There is a family $G$, with bit access at level $j+54$, retaining all earlier values and computing fixed-width subtraction:
--   $$
--   G(1x)=F(x),\qquad G(0x)=\bigl(F(\lambda(x))+2^{w(x)}-1-(F(\rho(x))\bmod 2^{w(x)})+1\bigr)\bmod 2^{w(x)}.
--   $$
--   If $F(\rho(x))\le F(\lambda(x))<2^{w(x)}$, this equals the ordinary nonnegative difference
--   $$G(0x)=F(\lambda(x))-F(\rho(x)).$$
--   The displayed complement uses nonnegative integer subtraction before the final addition. The width may be exponentially large; its binary representation is the polynomial-time object. This arithmetic interface supports signed numerator computations in a uniform arithmetic-to-Boolean simulation.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 6.1 proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904; fixed-width complement implementation of the signed integer arithmetic used for APS submission #893, Theorem 6.4.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_modular_subtraction (F : Word → ℕ) (j : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word) (width : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hW : ComputableTidilyInPolyTime width encBits encNat) :
    ∃ G : Word → ℕ, AtCHLevel (j+54) (NaturalBitLanguage G) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::x)=(F (left x)+(2^width x-(F (right x)%2^width x+1))+1)%2^width x) ∧
      (∀ x,F (right x)≤F (left x) → F (left x)<2^width x → G (false::x)=F (left x)-F (right x)) := by sorry
