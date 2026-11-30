-- Prove2me | Theorems.hex_f7.hex_92.Thm_Formalism_L2_Th1_F_Taylor_coeff_taylor0
-- name    : Formalism.L2.Th1.F.Taylor.coeff_taylor0
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:05:04.994447+00:00
-- url     : https://prove2.me/theorems/f792009a-e59b-4b4d-a55f-560147140a03
-- title:
--   Taylor: coeff taylor0
-- statement:
--   The Taylor construction uses the coeff taylor0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/Taylor.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/Taylor.lean#L12-L14

import Definitions.hex_1a.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EndoZInstance
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Taylor
open PowerSeries

theorem Formalism.L2.Th1.F.Taylor.coeff_taylor0 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (taylor0 f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by sorry
