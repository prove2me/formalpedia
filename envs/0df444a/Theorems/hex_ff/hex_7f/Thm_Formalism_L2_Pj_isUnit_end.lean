-- Prove2me | Theorems.hex_ff.hex_7f.Thm_Formalism_L2_Pj_isUnit_end
-- name    : Formalism.L2.Pj.isUnit_end
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:04.023955+00:00
-- url     : https://prove2.me/theorems/ff7f9d9d-879d-5697-8fc7-dbaa3edeb918
-- title:
--   Pj: is Unit end
-- statement:
--   The Pj construction uses the is Unit end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L243-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L243-L255

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarModuleHost

theorem Formalism.L2.Pj.isUnit_end {E W : Type} [Field E] [NumberField E] [AddCommGroup W] [Module E W] [Module (𝓞 E) W]
    [IsScalarTower (𝓞 E) E W] (s : nonZeroDivisors (𝓞 E)) :
    IsUnit (algebraMap (𝓞 E) (Module.End (𝓞 E) W) s) := by sorry
