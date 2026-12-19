-- Prove2me | Theorems.hex_e4.hex_cf.Thm_MixedPB_multiwinner_ejr_plus_iff_ejr_plus_up_to_one
-- name    : MixedPB.multiwinner_ejr_plus_iff_ejr_plus_up_to_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:43:54.240452+00:00
-- url     : https://prove2.me/theorems/e4cfca80-cc68-5451-ad55-7692217fdc05
-- title:
--   Multiwinner: EJR+ up to any project $\iff$ EJR+
-- statement:
--   **In multiwinner instances, EJR+ up to any project coincides with EJR+.**
--
--   Let $I$ be a multiwinner instance: every project costs $c(p)=1$ and the budget $B$ is a positive integer. Fix $\alpha\in\mathbb R$ and an outcome $P^*$. Then $P^*$ satisfies $\alpha$-budget EJR+ up to any project (Definition 3) if and only if it satisfies $\alpha$-budget EJR+ in the multiwinner sense (Definition 10). That is, the following two conditions are equivalent, for every nonempty group $N'$ and every project $p\in\bigcap_{i\in N'}A_i\setminus P^*$:
--
--   $$
--   \exists i\in N':\ \alpha\frac{|N'|B}{n} < |A_i\cap P^*| + 1
--   \qquad\Longleftrightarrow\qquad
--   \exists i\in N':\ \Big\lfloor \alpha\frac{|N'|B}{n}\Big\rfloor \le |A_i\cap P^*| .
--   $$
--
--   This is the fact used in the proof of Corollary 1 to transfer the guarantees of Theorems 1 and 2 to the multiwinner setting.
--
--   **Formalization Note** Only the unit-cost part of the multiwinner assumption is needed; the cost satisfaction $c(A_i\cap P^*)$ then equals the integer $|A_i\cap P^*|$, and the equivalence follows from $\lfloor x\rfloor\le m \iff x<m+1$ for integers $m$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 7.1 (Definition 10) and the proof of Corollary 1 ("EJR+ is equivalent to EJR+ up to one project in the multiwinner setting").

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB

theorem multiwinner_ejr_plus_iff_ejr_plus_up_to_one {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (I : Instance n P) (hI : IsMultiwinnerInstance I) (α : ℝ)
    (Pstar : Finset P) :
    EJRPlus I α Pstar ↔ MultiwinnerEJRPlus I α Pstar := by sorry

end MixedPB
