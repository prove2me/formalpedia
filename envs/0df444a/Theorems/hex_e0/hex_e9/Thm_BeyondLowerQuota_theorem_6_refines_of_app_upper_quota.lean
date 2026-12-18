-- Prove2me | Theorems.hex_e0.hex_e9.Thm_BeyondLowerQuota_theorem_6_refines_of_app_upper_quota
-- name    : BeyondLowerQuota.theorem_6_refines_of_app_upper_quota
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:37:13.160209+00:00
-- url     : https://prove2.me/theorems/e0e9a0ca-a511-5255-bc43-f93ef1083988
-- title:
--   Theorem 6, only if: upper quota forces a refinement of Adams-AV
-- statement:
--   Let $\mathbf w=(w_1,w_2,\dots)$ be a sequence of weight functions of finite positive length or of length $\infty$, and let $F_{\mathbf w}$ be the corresponding composite Thiele rule (each $w_j$ keeps the maximizers of $\operatorname{score}_{w_j}$ among the committees surviving $w_1,\dots,w_{j-1}$, starting from all committees of size $k$; all ties are kept). If $F_{\mathbf w}$ satisfies apportionment upper quota, then $F_{\mathbf w}$ is a refinement of Adams-AV:
--
--   $$F_{\mathbf w}(\mathbf A,k)\subseteq \text{Adams-AV}(\mathbf A,k)\quad\text{for every instance }(\mathbf A,k).$$
--
--   Here Adams-AV is the 2-composite Thiele rule with $w_1=(1,0,0,\dots)$ and $w_2=(1,1,\tfrac12,\tfrac13,\dots)$.
--
--   This is the "only if" direction of Theorem 6, the characterization of Adams-AV among composite Thiele rules.
--
--   **Formalization Note** Weight functions are not normalized, and weight functions that are identically zero are allowed; the statement covers every such sequence.
-- source:
--   A. Baychkov, M. Lackner, J. Maly, O. Nardi, J. Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, printed p. 10, Theorem 6; proof in Appendix A, printed pp. 21–24

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_49.hex_38.Def_BeyondLowerQuota_Apportionment

namespace BeyondLowerQuota

/-- The "only if" direction of Theorem 6 (arXiv:2606.19968v1, proof in Appendix A): a composite
Thiele rule satisfying apportionment upper quota is a refinement of Adams-AV. -/
theorem theorem_6_refines_of_app_upper_quota (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w)
    (h : SatisfiesAppUpperQuota (compositeThieleRule len w)) :
    Refines (compositeThieleRule len w) adamsAVRule := by sorry

end BeyondLowerQuota
