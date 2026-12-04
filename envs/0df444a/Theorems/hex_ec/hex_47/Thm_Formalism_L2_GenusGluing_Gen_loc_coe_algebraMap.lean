-- Prove2me | Theorems.hex_ec.hex_47.Thm_Formalism_L2_GenusGluing_Gen_loc_coe_algebraMap
-- name    : Formalism.L2.GenusGluing.Gen.loc_coe_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:44:03.917705+00:00
-- url     : https://prove2.me/theorems/ec47bfcd-3b69-584c-ad62-3720a3e320b9
-- title:
--   Gen: loc coe algebra Map
-- statement:
--   The Gen construction uses the loc coe algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/CommensurableHolds.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/CommensurableHolds.lean#L14-L15

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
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
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.loc_coe_algebraMap (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (𝓞 E) r : 𝓞 E) : E) = algebraMap F E (r : F) := by sorry
