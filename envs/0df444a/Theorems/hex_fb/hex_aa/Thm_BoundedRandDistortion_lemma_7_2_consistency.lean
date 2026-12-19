-- Prove2me | Theorems.hex_fb.hex_aa.Thm_BoundedRandDistortion_lemma_7_2_consistency
-- name    : BoundedRandDistortion.lemma_7_2_consistency
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:35.341513+00:00
-- url     : https://prove2.me/theorems/fbaa514c-8637-5531-a731-e2fc283147c6
-- title:
--   Lemma 7.2 — $r(\alpha R)<\beta$ implies strong $(\alpha,\beta)$-consistency
-- statement:
--   Let $\alpha\ge0$. For every biased metric: if $r(\alpha R)<\beta$ then the metric is strongly $(\alpha,\beta)$-consistent.
--
--   Differences from the source:
--   - reading: α unrestricted → 0 ≤ α; reason: Section 7 uses α as a nonnegative slack parameter (witness α = L_k/24 > 0); for α < 0 the pair a = b (s_{a≻a} = 1/2) can violate the conclusion
-- source:
--   arXiv:2602.08871v2, Lemma 7.2, p. 31 (PDF 33)

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Lemma 7.2 (PDF p. 33). For any biased metric and `α ≥ 0`: if `r(αR) < β` then the metric is
strongly `(α, β)`-consistent. -/
theorem lemma_7_2_consistency {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α β : ℝ) (hα : 0 ≤ α)
    (h : rFun E B (α * Rint E B) < β) :
    IsStronglyConsistent E B α β := by sorry

end BoundedRandDistortion
