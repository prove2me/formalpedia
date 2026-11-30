-- Prove2me | Theorems.hex_e8.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_embT_inj
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.embT_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:57:24.091626+00:00
-- url     : https://prove2.me/theorems/e8f9951e-f3a6-485f-9d99-5020fe0d7aee
-- title:
--   FL: emb T inj
-- statement:
--   The FL construction uses the emb T inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfTrace.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfTrace.lean#L12-L20

import Mathlib
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.embT_inj : Function.Injective (embT D) := by sorry
