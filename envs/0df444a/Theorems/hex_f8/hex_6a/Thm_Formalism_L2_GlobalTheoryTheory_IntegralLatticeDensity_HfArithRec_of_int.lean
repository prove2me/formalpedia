-- Prove2me | Theorems.hex_f8.hex_6a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_HfArithRec_of_int
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfArithRec_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:20:13.092159+00:00
-- url     : https://prove2.me/theorems/f86ad4ba-4a3e-4c06-9333-295d8b514384
-- title:
--   Integral Lattice Density: Hf Arith Rec of int
-- statement:
--   The Integral Lattice Density construction uses the Hf Arith Rec of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L402-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L402-L418

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfArithRec_of_int (h : HYYIntRec) : HfArithRec := by sorry
