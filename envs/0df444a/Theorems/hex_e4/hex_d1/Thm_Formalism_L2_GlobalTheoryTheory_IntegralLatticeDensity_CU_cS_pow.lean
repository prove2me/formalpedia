-- Prove2me | Theorems.hex_e4.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_pow
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.cS_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:15.017491+00:00
-- url     : https://prove2.me/theorems/e4d1fff7-1277-51bb-bd13-de0ea98f8c97
-- title:
--   CU: c S pow
-- statement:
--   The CU construction uses the c S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L134-L137

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.cS_pow (𝔞 : IdE D) (k : ℕ) : cS D (𝔞 ^ k) = cS D 𝔞 ^ k := by sorry
