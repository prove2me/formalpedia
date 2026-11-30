-- Prove2me | Theorems.hex_e1.hex_ac.Thm_APSCounting893_Main_uniform_indexed_formula_aggregation
-- name    : APSCounting893.Main.uniform_indexed_formula_aggregation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:49.168039+00:00
-- url     : https://prove2.me/theorems/e1ac06fc-53d5-5203-86af-a9e18d6e9cd6
-- title:
--   Uniform CH evaluation of binary-indexed sums and products
-- statement:
--   Let $N(x)$ be a polynomial-time computable binary count, let $s(x,i)$ be polynomial-time computable child parameters, and let $f_y$ be a uniform family of rational arithmetic formulas of depth at most $D$. Formula leaves use a common input family $v(x,a)$ with positive denominators, bit language in $C_jP$, and numerator and denominator bit lengths bounded by $2^{c(|x|+1)^d}$ uniformly over all leaf addresses $a$.
--
--   There are rational representation families for both aggregates
--   $$S_x=\sum_{i<N(x)}f_{s(x,i)}(v(x,\cdot)),\qquad
--   P_x=\prod_{i<N(x)}f_{s(x,i)}(v(x,\cdot)),$$
--   each with output bit language in
--   $$C_{j+17+4439(D+1)}P.$$
--   Each family has positive denominators and uniformly exponential numerator and denominator bit lengths. The count is binary and may be exponentially large. Empty sums and products are included.
--
--   This supplies the uniform variable-fan-in arithmetic used in interpolation, root coefficient formulas and Poisson products.
-- source:
--   Derived uniform implicit-formula implementation of Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 2.12(2–3), printed pp. 14–15 / PDF pp. 16–17, and the uniform gate constructions in Lemma 3.2 and Section 5.3 (Lemmas 5.10–5.12), https://arxiv.org/pdf/2602.17904. These are used by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4. The numerical hierarchy bound is an implementation bound.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_indexed_formula_aggregation
    (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word) (v : Word → Word → RationalPair)
    (D j c d : ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) (hDepth : ∀ x,(f x).depth ≤ D)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0 < (v x i).2) :
    (∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+17+4439*(D+1)) (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=∑ i : Fin (N x),(f (source (x,i.val))).eval (fun a=>(v x a).value)) ∧
    (∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+17+4439*(D+1)) (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=∏ i : Fin (N x),(f (source (x,i.val))).eval (fun a=>(v x a).value)) := by sorry
