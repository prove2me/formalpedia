-- Prove2me | Theorems.hex_ed.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_GP_int_mul_mem
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.int_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:17:55.914149+00:00
-- url     : https://prove2.me/theorems/edeebb31-4690-5118-aaa0-5f24d592a984
-- title:
--   GP: int mul mem
-- statement:
--   The GP construction uses the int mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L23-L28

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Theorems.hex_bd.hex_03.Thm_Formalism_L2_Th1_E_Tor_int_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.int_mul_mem {z x : D.host.E} (hz : IsIntegral ℤ z) (hx : x ∈ LL D) : z * x ∈ LL D := by sorry
