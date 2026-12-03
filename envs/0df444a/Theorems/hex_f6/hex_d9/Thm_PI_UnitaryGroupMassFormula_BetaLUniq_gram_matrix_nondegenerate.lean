-- Prove2me | Theorems.hex_f6.hex_d9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_gram_matrix_nondegenerate
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:30:03.020114+00:00
-- url     : https://prove2.me/theorems/f6d97c50-3752-5ea6-bb8e-78c496e2656c
-- title:
--   Beta LUniq: gram matrix nondegenerate
-- statement:
--   The Beta LUniq construction uses the gram matrix nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L188-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L188-L269

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open GN

theorem PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate : GramNondeg := by sorry
