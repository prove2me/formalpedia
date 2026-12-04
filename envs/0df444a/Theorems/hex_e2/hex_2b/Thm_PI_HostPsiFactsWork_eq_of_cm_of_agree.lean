-- Prove2me | Theorems.hex_e2.hex_2b.Thm_PI_HostPsiFactsWork_eq_of_cm_of_agree
-- name    : PI.HostPsiFactsWork.eq_of_cm_of_agree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:30:25.965636+00:00
-- url     : https://prove2.me/theorems/e22bd7ae-af9b-4f64-b2ed-b01255b3a7dd
-- title:
--   Host Psi Facts Work: eq of cm of agree
-- statement:
--   The Host Psi Facts Work construction uses the eq of cm of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L34-L56

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}

theorem PI.HostPsiFactsWork.eq_of_cm_of_agree (H : Host R) (φ ψ : H.E →+* ℂ)
    (hφ : φ ∈ H.cmType) (hψ : ψ ∈ H.cmType)
    (hF : ∀ x ∈ H.F, φ x = ψ x) : φ = ψ := by sorry
