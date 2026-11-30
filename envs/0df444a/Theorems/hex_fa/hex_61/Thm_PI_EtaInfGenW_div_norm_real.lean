-- Prove2me | Theorems.hex_fa.hex_61.Thm_PI_EtaInfGenW_div_norm_real
-- name    : PI.EtaInfGenW.div_norm_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:55:26.880416+00:00
-- url     : https://prove2.me/theorems/fa61af64-92b9-4578-a9cf-bc6cf3ea2514
-- title:
--   Eta Inf Gen W: div norm real
-- statement:
--   The Eta Inf Gen W construction uses the div norm real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L19-L24

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem PI.EtaInfGenW.div_norm_real (r : ℝ) (hr : r ≠ 0) :
    ((r : ℂ) / ((‖(r : ℂ)‖ : ℝ) : ℂ)) = if (r : ℂ).re < 0 then -1 else 1 := by sorry
