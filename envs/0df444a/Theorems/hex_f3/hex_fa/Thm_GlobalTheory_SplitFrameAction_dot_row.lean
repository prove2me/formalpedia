-- Prove2me | Theorems.hex_f3.hex_fa.Thm_GlobalTheory_SplitFrameAction_dot_row
-- name    : GlobalTheory.SplitFrameAction.dot_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:15.881762+00:00
-- url     : https://prove2.me/theorems/f3fac4db-64ac-5173-9517-819576587b34
-- title:
--   Split Frame Action: dot row
-- statement:
--   The Split Frame Action construction uses the dot row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L91-L95

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalGLExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFrameAction
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.SplitFrameAction.dot_row (t : E →ₐ[F] Fv F v) (Y : Matrix (Fin n) (Fin r) E) (i : Fin r) (q : Fin n → E) :
    (fun c => t ((Formalism.UG.cT (σ : E →+* E) Y * J) i c)) ⬝ᵥ (fun a => t (q a)) = t (pair σ J (fun a => Y a i) q) := by sorry
