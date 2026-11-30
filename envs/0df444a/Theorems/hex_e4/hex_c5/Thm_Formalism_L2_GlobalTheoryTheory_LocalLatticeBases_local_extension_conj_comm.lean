-- Prove2me | Theorems.hex_e4.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_extension_conj_comm
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_conj_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:21.682343+00:00
-- url     : https://prove2.me/theorems/e4c53ae7-f901-553b-a802-b76086d7fa39
-- title:
--   Local Lattice Bases: local extension conj comm
-- statement:
--   The Local Lattice Bases construction uses the local extension conj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/ComplementSmulLocalExtensionMatrix.lean#L97-L104

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_extension_conj_comm (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (t : E ⊗[F] v.adicCompletion F) :
    sigR σ (FiniteAdeleRing (𝓞 F) F) (localExtensionTensor v t) = localExtensionTensor v (sigR σ (v.adicCompletion F) t) := by sorry
