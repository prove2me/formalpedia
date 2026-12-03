-- Prove2me | Theorems.hex_f3.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_sigma_fix_K
-- name    : Formalism.L2.GlobalTheoryTheory.sigma_fix_K
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:52.776153+00:00
-- url     : https://prove2.me/theorems/f35e8b1c-e9d8-5ac1-84f1-5d631965dbaa
-- title:
--   Global Theory Theory: sigma fix K
-- statement:
--   The Global Theory Theory construction uses the sigma fix K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L11-L22

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField

theorem Formalism.L2.GlobalTheoryTheory.sigma_fix_K {R : Ranks} (H : Host R) (g : R.Psi) {x : H.E} (hx : x ∈ H.K) :
    H.sigmaOf (g : R.GG) x = x := by sorry
