-- Prove2me | Theorems.hex_fa.hex_77.Thm_FoundationsML_MultiClass_lp_mcsvm_optimal_interpolation_exponent
-- name    : FoundationsML.MultiClass.lp_mcsvm_optimal_interpolation_exponent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:57.656723+00:00
-- url     : https://prove2.me/theorems/fa7782ca-f8e4-5dbb-ace5-7fa861845c60
-- title:
--   Optimizing $\inf_{q\ge p}(q^*)^{1/2}c^{1/q^*}$: equals $\sqrt{p^*}\,c^{1-1/p}$ if $p>\frac{2\log c}{2\log c-1}$ and $\sqrt{2e\log c}$ otherwise
-- statement:
--   This is the optimization in Remark 5 of Lei, Dogan, Zhou and Kloft. It turns the Gaussian-complexity bound for $\ell_p$-norm multi-class SVMs, which contains $\inf_{q\ge p}(q^*)^{1/2}c^{1/q^*}$ (Corollary 17 (a)), into an explicit dependence on the number of classes $c$.
--
--   Let $c\ge2$ be an integer, $L=\log c$, and $p\ge1$. For $q>1$ let $q^*=q/(q-1)$ be the conjugate exponent, and put
--   $$
--   f(q)=\sqrt{q^*}\;c^{1/q^*}=\sqrt{\frac q{q-1}}\;c^{(q-1)/q}.
--   $$
--   Consider the infimum of $f$ over $D=\{q:\ q\ge p,\ q>1\}$. Then:
--
--   1. if $p>\dfrac{2L}{2L-1}$, the infimum is attained at $q=p$ and equals $\sqrt{p^*}\,c^{1-1/p}$;
--   2. if $p\le\dfrac{2L}{2L-1}$, the infimum is attained at the $q$ with $q^*=2L$ and equals $\sqrt{2e\log c}$.
--
--   The function $t\mapsto t^{1/2}c^{1/t}$ is decreasing on $(0,2\log c]$ and increasing afterwards. Consequently the bound of Corollary 17 (a) depends on $c$ polynomially, with exponent $1/p^*$, for large $p$, and only logarithmically, like $\sqrt{\log c}$, for $p$ close to $1$.
--
--   **Formalization Note** The statement asserts `IsLeast` of the image $f(D)$ in each case, which records both attainment and the lower bound. The value $q=1$ ($q^*=\infty$) is excluded from $D$, since it contributes $+\infty$ to the paper's infimum.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.3, Remark 5 (after Corollary 17), p. 17

import Mathlib

namespace FoundationsML.MultiClass

theorem lp_mcsvm_optimal_interpolation_exponent (c : ℕ) (hc : 2 ≤ c) (p : ℝ) (hp : 1 ≤ p) :
    let L := Real.log c
    let f : ℝ → ℝ := fun q => Real.sqrt (q / (q - 1)) * (c : ℝ) ^ ((q - 1) / q)
    let D := {q : ℝ | p ≤ q ∧ 1 < q}
    (2 * L / (2 * L - 1) < p →
      IsLeast (f '' D) (Real.sqrt (p / (p - 1)) * (c : ℝ) ^ (1 - 1 / p))) ∧
    (p ≤ 2 * L / (2 * L - 1) → IsLeast (f '' D) (Real.sqrt (2 * Real.exp 1 * L))) := by sorry

end FoundationsML.MultiClass
