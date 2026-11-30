-- Prove2me | Theorems.hex_eb.hex_5c.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_grad_eq_zero_of_mem_sq
-- name    : ReciprocityTheory.AnForm.R.JacobianCriterionAlt.grad_eq_zero_of_mem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T09:32:42.317945+00:00
-- url     : https://prove2.me/theorems/eb5cc7dc-bad3-4f17-b18a-bb2d2ac236cd
-- title:
--   Jacobian Criterion Alt: grad eq zero of mem sq
-- statement:
--   The Jacobian Criterion Alt construction uses the grad eq zero of mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/JacChartA.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/JacChartA.lean#L82-L88

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Lemmata_GeneralBFactLeftMore_Imports
import Definitions.hex_cf.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.JacobianCriterionAlt
open MvPolynomial IsLocalRing
noncomputable section
variable {n : ℕ}

theorem ReciprocityTheory.AnForm.R.JacobianCriterionAlt.grad_eq_zero_of_mem_sq (p : Fin n → ℂ) {q : MvPolynomial (Fin n) ℂ}
    (hq : q ∈ ptI p ^ 2) : gradP p q = 0 := by sorry
