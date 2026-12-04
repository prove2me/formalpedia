-- Prove2me | Theorems.hex_dd.hex_8f.Thm_Formalism_L2_KerInert_WAP_Phi_tensInt
-- name    : Formalism.L2.KerInert.WAP.Phi_tensInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:03:13.105267+00:00
-- url     : https://prove2.me/theorems/dd8f3364-1c71-56bf-89de-5a6ba7df2374
-- title:
--   WAP: Phi tens Int
-- statement:
--   The WAP construction uses the Phi tens Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L122-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L122-L158

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.WAP.Phi_tensInt (v : HeightOneSpectrum (𝓞 (fixF E))) (b : 𝓞 E) {z : E ⊗[fixF E] v.adicCompletion (fixF E)}
    (hz : z ∈ PI.UnitaryApproxDefs.tensInt (F := fixF E) (v.adicCompletion (fixF E)) (PI.UnitaryApproxDefs.intOE E)
      (v.adicCompletionIntegers (fixF E)).toSubring) :
    Phi v (b : E) z ∈ v.adicCompletionIntegers (fixF E) := by sorry
