-- Prove2me | Theorems.hex_fb.hex_52.Thm_UpperTheory_V_InvT_fderiv_invTL_one
-- name    : UpperTheory.V.InvT.fderiv_invTL_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:08:30.206383+00:00
-- url     : https://prove2.me/theorems/fb52f539-e236-5208-828f-f2e4f270b609
-- title:
--   Inv T: fderiv inv TL one
-- statement:
--   The Inv T construction uses the fderiv inv TL one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L143-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L143-L164

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
open scoped ContDiff
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {a : ℕ}
variable [CompleteSpace A]

theorem UpperTheory.V.InvT.fderiv_invTL_one (X : Fin a → Fin a → A) :
    fderiv ℝ invTL (Matrix.of.symm (1 : Matrix (Fin a) (Fin a) A)) X = Matrix.of.symm (-(Matrix.of X)ᵀ) := by sorry
