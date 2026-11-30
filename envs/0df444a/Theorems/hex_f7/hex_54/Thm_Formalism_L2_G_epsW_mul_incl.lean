-- Prove2me | Theorems.hex_f7.hex_54.Thm_Formalism_L2_G_epsW_mul_incl
-- name    : Formalism.L2.G.epsW_mul_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:18:17.621461+00:00
-- url     : https://prove2.me/theorems/f7543dab-0e2a-5bae-9d48-c7fea2baf586
-- title:
--   G: eps W mul incl
-- statement:
--   The G construction uses the eps W mul incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapE.lean#L120-L124

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F]
variable (E : Type) [Field E] [Algebra F E]

theorem Formalism.L2.G.epsW_mul_incl (w : HeightOneSpectrum (𝓞 F)) (e : E) :
    epsW F E w * inclE (F := F) (FiniteAdeleRing (𝓞 F) F) e = iE F E w (inclE (F := F) (w.adicCompletion F) e) := by sorry
