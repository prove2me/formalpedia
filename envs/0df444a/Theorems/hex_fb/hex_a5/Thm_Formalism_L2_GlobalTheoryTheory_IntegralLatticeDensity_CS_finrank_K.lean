-- Prove2me | Theorems.hex_fb.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_finrank_K
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.finrank_K
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:44.44105+00:00
-- url     : https://prove2.me/theorems/fba53494-a577-51c7-b54e-d4b30719f004
-- title:
--   CS: finrank K
-- statement:
--   The CS construction uses the finrank K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L473-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L473-L492

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_0c.hex_a4.Thm_Formalism_HC_HostRaw_finrank_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Polynomial
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.finrank_K : Module.finrank ℚ D.host.K = 2 := by sorry
