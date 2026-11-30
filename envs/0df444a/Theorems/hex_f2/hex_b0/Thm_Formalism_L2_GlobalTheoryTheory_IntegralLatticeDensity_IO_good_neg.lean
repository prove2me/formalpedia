-- Prove2me | Theorems.hex_f2.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_neg
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.good_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:39:07.231585+00:00
-- url     : https://prove2.me/theorems/f2b02132-b68c-45bc-b9d7-920ecfc7eb3c
-- title:
--   IO: good neg
-- statement:
--   The IO construction uses the good neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfGen.lean#L25-L29

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.good_neg {u : ℂ} (hu : Good D u) : Good D (-u) := by sorry
