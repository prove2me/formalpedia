-- Prove2me | Theorems.hex_dc.hex_4f.Thm_OAI_TraceConeClassification_closed_ideal_weight_exists
-- name    : OAI.TraceConeClassification.closed_ideal_weight_exists
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T13:49:54.478673+00:00
-- url     : https://prove2.me/theorems/dc4fbdcc-d0d0-5d61-8417-6db71f8d2404
-- title:
--   (1.1) — every closed two-sided ideal I of a C*-algebra has an extended trace τ_I that is 0 on I₊ and ∞ elsewhere
-- statement:
--   Let $A$ be a non-unital complex C*-algebra (with its usual order of positive elements) and let $I\subseteq A$ be a norm-closed two-sided ideal, given as a complex star-subalgebra that is closed in $A$ and absorbs multiplication on both sides ($xy\in I$ whenever $y\in I$, and whenever $x\in I$). Then there is an extended trace $\tau$ on $A$ (an additive, positively homogeneous, tracial, lower-semicontinuous map $A_+\to[0,\infty]$ with $\tau(0)=0$; bundle `Def_TraceIdealTransportSupport`) with
--   $$\tau(a)=\begin{cases}0,& a\in I,\\ \infty,& a\notin I\end{cases}\qquad(a\in A_+).$$
--
--   This is the paper's display (1.1), p. 2: "In particular, every closed two-sided ideal $I$ contributes the weight" $\tau_I$, displayed as $0$ on $I_+$ and $\infty$ on $C_+\setminus I_+$; the statement here is that this function belongs to the cone $T(C)$ of extended traces. OpenAI's challenge uses this statement to define the weight of a closed ideal by choice.
--
--   Source: OpenAI's openai/math, result family 301 ("Trace cones and Razak–Jacelon stabilization"), comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5, published here verbatim apart from the challenge's namespace and variable lines being repeated around it. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), (1.1), p. 2, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {A}

theorem closed_ideal_weight_exists
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (hright : ∀ (x y : A), x ∈ I → x * y ∈ I) :
    ∃ τ : ExtendedTrace A, ∀ a : Positive A, τ a = if a.1 ∈ I then 0 else ∞ := by
  sorry

end TraceConeClassification
end

end OAI
