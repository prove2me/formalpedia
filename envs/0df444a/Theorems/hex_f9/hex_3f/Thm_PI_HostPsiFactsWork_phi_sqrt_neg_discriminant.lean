-- Prove2me | Theorems.hex_f9.hex_3f.Thm_PI_HostPsiFactsWork_phi_sqrt_neg_discriminant
-- name    : PI.HostPsiFactsWork.phi_sqrt_neg_discriminant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:08:50.126032+00:00
-- url     : https://prove2.me/theorems/f93ff476-c8fa-4e52-9598-927a5169fbb6
-- title:
--   Host Psi Facts Work: phi sqrt neg discriminant
-- statement:
--   The Host Psi Facts Work construction uses the phi sqrt neg discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L11-L12

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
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

theorem PI.HostPsiFactsWork.phi_sqrt_neg_discriminant (H : Host R) :
    H.φ₀ (H.sqd) = Complex.I * (Real.sqrt (H.d : ℝ) : ℂ) := by sorry
