-- Prove2me | Theorems.hex_e6.hex_02.Thm_SignOpNorm_lemma2_reduction_to_h
-- name    : SignOpNorm.lemma2_reduction_to_h
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:11:35.379806+00:00
-- url     : https://prove2.me/theorems/e60277f1-6b25-51e5-8cb3-5efa6ba9d80b
-- title:
--   Lemma 2: reduction of $J(f)$ to $\int_0^1 h_f$
-- statement:
--   Let $f$ be continuous on $I=[-1,1]$ and $h_f(x)=f(x)-f(-x)$. Then $h_f$ is continuous on $[0,1]$, $h_f(0)=0$, and
--   $$J(f)=\int_0^1 f(x)\,dx-\int_{-1}^0 f(x)\,dx=\int_0^1 h_f(x)\,dx.$$
--
--   This identity turns every estimate on $J$ into a pointwise estimate on the odd part $h_f$ over $[0,1]$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Lemma 2 (Reduction to h_f)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem lemma2_reduction_to_h (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ContinuousOn (hfun f) (Set.Icc 0 1) ∧ hfun f 0 = 0 ∧
    J f = (∫ x in (0 : ℝ)..1, f x) - (∫ x in (-1 : ℝ)..0, f x) ∧
    J f = ∫ x in (0 : ℝ)..1, hfun f x := by sorry

end SignOpNorm
