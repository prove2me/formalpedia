-- Prove2me | Theorems.hex_f2.hex_46.Thm_APSCounting893_Main_uniform_rational_layer
-- name    : APSCounting893.Main.uniform_rational_layer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:19.589048+00:00
-- url     : https://prove2.me/theorems/f246cb27-ae2b-5c5e-abb9-ec5592d5f1bd
-- title:
--   A uniform parallel rational arithmetic layer in the counting hierarchy
-- statement:
--   Let a word-addressed data family $F$ represent rational values $V_F(u)$ by a sign bit, a numerator magnitude and a positive denominator at each node $u$. Assume its bit language lies at counting level $j$ and its values have a uniform exponential binary-length bound. Let the node tag, child count $N(u)$ and child address $\delta(u,i)$ be computable in ordinary polynomial time on binary encodings.
--
--   There is a data family $G$ with bit access at level $j+4439$, another uniform exponential binary-length bound, positive denominators at all nodes and $G(1x)=F(x)$. Its node values implement one complete parallel arithmetic layer:
--   $$V_G(u)=\begin{cases}-V_F(\delta(u,0))&\mathrm{tag}(u)=1,\\V_F(\delta(u,0))^{-1}&\mathrm{tag}(u)=2,\\\prod_{i<N(u)}V_F(\delta(u,i))&\mathrm{tag}(u)=3,\\\sum_{i<N(u)}V_F(\delta(u,i))&\mathrm{tag}(u)=4,\\V_F(u)&\text{otherwise}.\end{cases}$$
--   The total reciprocal sends zero to zero. Child counts may have exponential numerical value. All height constants and machines are fixed before the input word. This layer operation supplies the induction step for the uniform simulation of constant-depth rational arithmetic.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 and proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Explicit parallel-layer implementation for APS submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_layer (F tag N : Word → ℕ) (child : Word × ℕ → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hDen : RationalNodeDenominatorsPositive F)
    (hTag : ComputableTidilyInPolyTime tag encBits encNat)
    (hCount : ComputableTidilyInPolyTime N encBits encNat)
    (hChild : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+4439) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧ RationalNodeDenominatorsPositive G ∧
      (∀ u,rationalNodeValue G u=rationalNodeLayer (rationalNodeValue F) tag N child u) := by sorry
