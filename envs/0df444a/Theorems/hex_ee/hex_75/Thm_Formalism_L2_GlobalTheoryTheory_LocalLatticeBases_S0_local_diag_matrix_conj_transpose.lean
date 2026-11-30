-- Prove2me | Theorems.hex_ee.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_diag_matrix_conj_transpose
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_diag_matrix_conj_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:39:19.171809+00:00
-- url     : https://prove2.me/theorems/ee7562cd-626e-5d6d-9b3e-a9c31a8fa84e
-- title:
--   S0: local diag matrix conj transpose
-- statement:
--   The S0 construction uses the local diag matrix conj transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/ComplementSmulLocalExtensionMatrix.lean#L201-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/ComplementSmulLocalExtensionMatrix.lean#L201-L208

import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_diag_matrix_conj_transpose (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) :
    cT (sigR σ (FiniteAdeleRing (𝓞 F) F)) (localDiagMatrix v M) = localDiagMatrix v (cT (sigR σ (v.adicCompletion F)) M) := by sorry
