-- Prove2me | Theorems.hex_e2.hex_9a.Thm_OAI_Computability_VPVNP_Standalone_vp_ne_vnp
-- name    : OAI.Computability.VPVNP.Standalone.vp_ne_vnp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T16:21:49.833899+00:00
-- url     : https://prove2.me/theorems/e29a3f1c-2a66-51d4-9a71-dcfaaebc458a
-- title:
--   VP and VNP are different over every field
-- statement:
--   "We prove that VP differs from VNP over every field." (Abstract, p. 1.)
--
--   For every field $F$, the classes VP and VNP of `Def_OAIVPVNP` are different as predicates on families of polynomials over $F$ in the variables $Z_{i,b}$, $i < n$, $b \in \{0,1\}$ (index type `Fin n × Bool` at index $n$): some such family lies in exactly one of the two classes.
--
--   Formalization note: the statement is the separation of the exact classes, as in the abstract's sentence. The paper's Theorem 1.1 (p. 2) is stronger: "Over every field, border circuits for $f_n$ require $\exp(\Omega((\log n)^{5/4}))$ gates. This is so even measuring approximation in degree $n$ only", for an explicit family $f_n(Z) = \sum_{x \in \{0,1\}^n} c_x Z_{1,x_1} \cdots Z_{n,x_n}$ in variables of the same shape. Neither the border (approximate) circuits, nor the explicit family, nor the quantitative bound are stated here.
--
--   Source: OpenAI's openai/math, result family 379, comparator challenge `lean/ComparatorChallenges/VPVNP.lean` at commit 3344da5, the theorem `vp_ne_vnp`, published here verbatim apart from its docstring ("The two nonuniform classes differ over each field."). Preprint: OpenAI, [VP and VNP are different](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf) (November 23, 2026). OpenAI's release notes say the November 24 papers "Paths, trees and grids separate Valiant's hierarchy" and "Circuit lower bounds for Hamiltonian cycle and the permanent" subsume it.
-- source:
--   OpenAI, "VP and VNP are different" (preprint, November 23, 2026), Abstract, p. 1, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf; OpenAI Math Release, result family 379; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VPVNP.lean, Apache License 2.0

import Definitions.hex_ca.hex_5b.Def_OAIVPVNP

namespace OAI

namespace Computability.VPVNP.Standalone

universe u

theorem vp_ne_vnp (F : Type u) [Field F] :
    (Valiant.Project.IsVP : Valiant.Project.Family F (fun n => Fin n × Bool) → Prop) ≠
      Valiant.Project.IsVNP := by
  sorry

end Computability.VPVNP.Standalone

end OAI
