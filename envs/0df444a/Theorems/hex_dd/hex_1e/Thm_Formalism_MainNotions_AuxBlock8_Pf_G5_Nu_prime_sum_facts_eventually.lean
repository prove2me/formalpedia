-- Prove2me | Theorems.hex_dd.hex_1e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_prime_sum_facts_eventually
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.prime_sum_facts_eventually
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:45.43312+00:00
-- url     : https://prove2.me/theorems/dd1e20b5-4bff-53b4-b438-7f3aea135f75
-- title:
--   Nu: prime sum facts eventually
-- statement:
--   The Nu construction uses the prime sum facts eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L27-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L27-L369

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
set_option maxHeartbeats 8000000

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.prime_sum_facts_eventually (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → adm5 D L K (eps / 48) → NumG5' D L K C (L.sc.b ^ (x ^ (-(eps / 2)))) := by sorry
