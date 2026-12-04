-- Prove2me | Theorems.hex_db.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_pair_of_mem_dualL
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pair_of_mem_dualL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:16.737899+00:00
-- url     : https://prove2.me/theorems/db7f192b-acfd-5e7b-bf9f-9f10f61ca761
-- title:
--   Trace Integrality: pair of mem dual L
-- statement:
--   The Trace Integrality construction uses the pair of mem dual L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L15-L26

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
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
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pair_of_mem_dualL (hc : Formalism.BasicNotions.CMData F E) (S : Formalism.BasicNotions.HSpace E)
    (Λ : Submodule (𝓞 E) (Fin S.rank → E)) {b : Fin S.rank → E} (hb : b ∈ Formalism.L2.Herm.dualL hc S Λ) :
    ∀ a ∈ Λ, hform (hc.sig : E →+* E) S.gram a b ∈ (algebraMap (𝓞 E) E).range := by sorry
