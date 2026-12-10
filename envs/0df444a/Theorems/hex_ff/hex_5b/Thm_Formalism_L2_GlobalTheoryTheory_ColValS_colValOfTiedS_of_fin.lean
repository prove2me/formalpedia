-- Prove2me | Theorems.hex_ff.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_of_fin
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_of_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:18:52.108871+00:00
-- url     : https://prove2.me/theorems/ff5bfe2d-7dcb-54ed-8d35-443e928c33ac
-- title:
--   Col Val S: col Val Of Tied S of fin
-- statement:
--   The Col Val S construction uses the col Val Of Tied S of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfFin.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValOfTiedSOfFin.lean#L28-L32

import Definitions.hex_a1.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
import Definitions.hex_95.hex_5c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfRest
import Definitions.hex_ea.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfFin
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_04.hex_44.Thm_Formalism_L2_G_Triv_adm3
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_of_fin
    (h : ∀ D : D7, ∀ F : Formalism.L2.Forms.ColsTiedSym D, flipTwoThree.adm3 D → ∀ (u : D.what₂.Word) (B : ColBase D u),
      B.rho = rhoC D → FinCo (F.forms u).to0 B) :
    Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility := by sorry
