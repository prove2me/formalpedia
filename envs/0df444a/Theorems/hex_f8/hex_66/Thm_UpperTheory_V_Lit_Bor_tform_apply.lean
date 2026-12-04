-- Prove2me | Theorems.hex_f8.hex_66.Thm_UpperTheory_V_Lit_Bor_tform_apply
-- name    : UpperTheory.V.Lit.Bor.tform_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:52:00.936781+00:00
-- url     : https://prove2.me/theorems/f866e71e-13ba-5836-bf11-1c3c7332ed1c
-- title:
--   Bor: tform apply
-- statement:
--   The Bor construction uses the tform apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/DerivativeRightTranslateL2.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/BorelHarmonicForms/DerivativeRightTranslateL2.lean#L91-L93

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.V.Lit.Bor.tform_apply {d : ℕ} (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (G : Matrix (Fin d) (Fin d) ℂ) (x y : W ⊗[ℂ] (Fin d → ℂ)) :
    tform H G x y = ∑ i, ∑ j, G i j * H (cmp i x) (cmp j y) := by sorry
