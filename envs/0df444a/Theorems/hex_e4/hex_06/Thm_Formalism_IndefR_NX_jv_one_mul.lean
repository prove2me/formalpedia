-- Prove2me | Theorems.hex_e4.hex_06.Thm_Formalism_IndefR_NX_jv_one_mul
-- name    : Formalism.IndefR.NX.jv_one_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:26.257419+00:00
-- url     : https://prove2.me/theorems/e406b50a-f795-559c-acca-c29917aab97d
-- title:
--   NX: jv one mul
-- statement:
--   The NX construction uses the jv one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L197-L207

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem Formalism.IndefR.NX.jv_one_mul (v : HeightOneSpectrum (𝓞 F)) (z : AF F ⊗[F] E) :
    jv v 1 * z = jv v (Formalism.UG.prV (E := E) v (backT z)) := by sorry
