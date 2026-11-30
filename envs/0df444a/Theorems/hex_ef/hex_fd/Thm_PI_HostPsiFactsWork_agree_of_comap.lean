-- Prove2me | Theorems.hex_ef.hex_fd.Thm_PI_HostPsiFactsWork_agree_of_comap
-- name    : PI.HostPsiFactsWork.agree_of_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:55:40.488242+00:00
-- url     : https://prove2.me/theorems/effd58b3-582c-5d5f-8499-7323a523632e
-- title:
--   Host Psi Facts Work: agree of comap
-- statement:
--   The Host Psi Facts Work construction uses the agree of comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMTypeEmbeddings/OnePsi.lean#L58-L71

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

theorem PI.HostPsiFactsWork.agree_of_comap (H : Host R) (φ ψ : H.E →+* ℂ)
    (h : (InfinitePlace.mk φ).comap (algebraMap H.F H.E) =
      (InfinitePlace.mk ψ).comap (algebraMap H.F H.E)) :
    ∀ x ∈ H.F, φ x = ψ x := by sorry
