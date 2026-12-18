-- Prove2me | Theorems.hex_e2.hex_5e.Thm_UpperTheory_V_Af_wdAway
-- name    : UpperTheory.V.Af.wdAway
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:35:03.880725+00:00
-- url     : https://prove2.me/theorems/e25e1df5-060f-5838-8840-86b18a93074f
-- title:
--   Af: wd Away
-- statement:
--   The Af construction uses the wd Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/WDAway.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/WDAway.lean#L19-L39

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_ad.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_WDAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne

theorem UpperTheory.V.Af.wdAway :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.WDAway := by sorry
