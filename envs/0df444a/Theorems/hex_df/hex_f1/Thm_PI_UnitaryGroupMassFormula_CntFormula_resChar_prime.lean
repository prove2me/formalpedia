-- Prove2me | Theorems.hex_df.hex_f1.Thm_PI_UnitaryGroupMassFormula_CntFormula_resChar_prime
-- name    : PI.UnitaryGroupMassFormula.CntFormula.resChar_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:55:41.583961+00:00
-- url     : https://prove2.me/theorems/dff1a2f6-341c-55ec-97d7-253a0c3addad
-- title:
--   Cnt Formula: res Char prime
-- statement:
--   The Cnt Formula construction uses the res Char prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L20-L23

import Mathlib
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
import Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField IsDedekindDomain
set_option linter.style.haveILetI false
variable {K : Type} [Field K] [NumberField K]

theorem PI.UnitaryGroupMassFormula.CntFormula.resChar_prime (p : HeightOneSpectrum (𝓞 K)) : (resChar p).Prime := by sorry
