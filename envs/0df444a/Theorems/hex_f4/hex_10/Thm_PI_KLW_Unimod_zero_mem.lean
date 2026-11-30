-- Prove2me | Theorems.hex_f4.hex_10.Thm_PI_KLW_Unimod_zero_mem
-- name    : PI.KLW.Unimod.zero_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T21:43:47.890432+00:00
-- url     : https://prove2.me/theorems/f41088b6-3c36-4466-8125-cd61423501f3
-- title:
--   Unimod: zero mem
-- statement:
--   The Unimod construction uses the zero mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalLatticeIsomorphism/RpOfIsIntegral.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalLatticeIsomorphism/RpOfIsIntegral.lean#L111-L112

import Definitions.hex_eb.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_LatticeFromNormOne
import Definitions.hex_f1.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_RpOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open PI PI.KLW
variable {K : Type} [Field K] [NumberField K] {c : K →+* K} {p : ℕ} {ι : Type} [Fintype ι]
  {L : Set (ι → K)}

theorem PI.KLW.Unimod.zero_mem (hL : Unimod K c p L) : (0 : ι → K) ∈ L := by sorry
