-- Prove2me | Theorems.hex_e2.hex_1c.Thm_EFXMultigraph_caseD_E8_poly
-- name    : EFXMultigraph.caseD_E8_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:04.775343+00:00
-- url     : https://prove2.me/theorems/e21caac4-f0a5-5224-b3bc-ba8110397be1
-- title:
--   Lemma E.8 in polynomial time
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume $d \ge 1$, $\ell \ge 1$, the conclusions of Lemma E.1 and Lemma E.5, and the dual condition (items 3–4 of Corollary E.6). Assume moreover that the inequality of Lemma E.8 fails:
--   $$a_{r_1,q} \cup b_{p,r_1} \cup \bigcup_{i\in[d]} b_{q_i,r_1} \preceq_{r_1} b_{q,r_1} \cup a_{r_1,p} \cup \bigcup_{i\in[d]} a_{r_1,q_i}.$$
--   Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of Lemma E.8: the proof reallocates the bundles of $p$, $q$ and $r_1$ and applies Lemma E.7 with $t = q$ and $s = r_1$.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.8 (p. 51)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma E.8, polynomial-time form: in main case D with `d ≥ 1`, `ℓ ≥ 1`, the conditions of Lemma E.1, Lemma E.5 and Corollary E.6, if the inequality of Lemma E.8 fails, a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_E8_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ ¬ CaseDE8Ineq U X p d q l r := by sorry

end EFXMultigraph
