-- Prove2me | Theorems.hex_f7.hex_b3.Thm_APSCounting893_Main_field_generic_linear_noether_normalization
-- name    : APSCounting893.Main.field_generic_linear_noether_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:06:10.008673+00:00
-- url     : https://prove2.me/theorems/f7b38dab-9137-4fbe-a286-8f055dcb1112
-- title:
--   Generic prescribed linear normalization in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed, let $n\ge1$, and let $Y\subset K^{n+1}$ be an irreducible algebraic set of dimension $n$. For $c\in K^n$, write
--   $$
--   \pi_c(y)_i=y_i-c_i y_{n+1}.
--   $$
--   There is a nonempty Zariski-open set $O\subset K^n$ such that every $c\in O$ gives a Noether normalization
--   $$
--   \pi_c:Y\longrightarrow K^n.
--   $$
--   Precisely, the actual morphism is finite and surjective, its pullback on coordinate rings is injective, and every coordinate on $Y$ satisfies a monic equation over the projection-coordinate ring.
--
--   This is the prescribed shear-projection form of generic linear normalization, valid in arbitrary characteristic. All coordinate rings and dimensions are those of the actual algebraic set.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15, printed p. 15, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Prescribed projections pi_c(y)_i=y_i-c_i y_{n+1} for a dimension-n irreducible subset of affine (n+1)-space.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.field_generic_linear_noether_normalization
    (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n)
    (Y : Set (Affine K (n+1))) (hirr : IrreducibleAffine Y)
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞)) :
    ∃ O : Set (Affine K n), O.Nonempty ∧ RelativeOpen Set.univ O ∧
      ∀ c ∈ O, FieldGeometry.IsNormalization Y c := by sorry
