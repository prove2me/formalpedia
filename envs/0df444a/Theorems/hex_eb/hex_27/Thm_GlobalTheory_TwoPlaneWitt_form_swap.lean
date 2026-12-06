-- Prove2me | Theorems.hex_eb.hex_27.Thm_GlobalTheory_TwoPlaneWitt_form_swap
-- name    : GlobalTheory.TwoPlaneWitt.form_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:10.098087+00:00
-- url     : https://prove2.me/theorems/eb277e03-3dd7-57e6-b9f1-ea7d72e9d16e
-- title:
--   Two Plane Witt: form swap
-- statement:
--   The Two Plane Witt construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsWittFrameExtend.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsWittFrameExtend.lean#L41-L46

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
import Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwoPlaneFrame
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_9a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsWittFrameExtend
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PlaneTwo GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.TwoPlaneWitt
open Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem GlobalTheory.TwoPlaneWitt.form_swap {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) (x y : Fin n → E) : form σ J x y = -σ (form σ J y x) := by sorry
