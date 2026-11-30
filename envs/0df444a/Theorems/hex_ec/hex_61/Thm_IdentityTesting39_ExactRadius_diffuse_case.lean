-- Prove2me | Theorems.hex_ec.hex_61.Thm_IdentityTesting39_ExactRadius_diffuse_case
-- name    : IdentityTesting39.ExactRadius.diffuse_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:19:57.659172+00:00
-- url     : https://prove2.me/theorems/ec612aa3-c9e0-4de2-a3e7-5c0ef99c49eb
-- title:
--   Theorem 2.1 in the diffuse regime $\max_i q_i<1/8$
-- statement:
--   Let $q$ be a probability vector on a finite label set $\iota$ whose largest atom $q_{i_0}$ satisfies $q_{i_0}<1/8$ (a *diffuse* reference), and let $\varepsilon>0$ be a radius for which some probability vector $p$ has $\operatorname{TV}(p,q)>\varepsilon$. Let $N^*(q,\varepsilon)$ be the least admissible fixed sample count (randomized tests with both errors at most $1/3$ against all strict alternatives), and let
--
--   $$R(q,\varepsilon,i_0)=\inf\{n\ge 1/\varepsilon:\ A_n(q,\varepsilon)\ge 1\}$$
--
--   be the sample root of the all-coordinate moment program $A_n$.
--
--   There are absolute constants $c,C>0$ such that for every such instance an admissible sample count exists and
--
--   $$c\,R(q,\varepsilon,i_0)\le m\quad\text{for every admissible } m,\qquad N^*(q,\varepsilon)\le C\,R(q,\varepsilon,i_0).$$
--
--   This is the diffuse half of Theorem 2.1; together with the large-atom case (§6.4) and the point-mass case it yields the full characterization.
--
--   **Formalization Note** The statement mirrors the milestone `sec6_4_large_atom` with the hypothesis $1/8\le q_{i_0}<1$ replaced by $q_{i_0}<1/8$.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §10 (printed p.13, PDF p.14), last paragraph: the diffuse case of Theorem 2.1, combining §4 (upper test), §7 (reservoir, ε ≤ 1/256) and §9 (deficit-preserving prior, ε ≥ 1/256)

import Definitions.hex_38.hex_fa.Def_IdentityTesting39_ExactRadius_MomentPrograms

namespace IdentityTesting39.ExactRadius

/-- §§7, 9, 10, printed pp.10–13 / PDF pp.11–15: the diffuse case of Theorem 2.1. -/
theorem diffuse_case :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ → q i₀ < 1/8 →
      (∀ m ∈ admissibleSizes q ε, c*sampleRoot q ε i₀ ≤ (m : ℝ)) ∧
      (admissibleSizes q ε).Nonempty ∧
      (sampleComplexity q ε : ℝ) ≤ C*sampleRoot q ε i₀ := by sorry

end IdentityTesting39.ExactRadius
