-- Prove2me | Theorems.hex_f0.hex_ae.Thm_GlobalTheory_ComplementaryForms_exists_basis_D
-- name    : GlobalTheory.ComplementaryForms.exists_basis_D
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:46:20.752297+00:00
-- url     : https://prove2.me/theorems/f0aeaaf1-9594-51a8-bc12-cfbe145cf797
-- title:
--   Complementary Forms: exists basis D
-- statement:
--   The Complementary Forms construction uses the exists basis D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplementaryModuleEqTopFormsOfFiniteCover.lean#L50-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplementaryModuleEqTopFormsOfFiniteCover.lean#L50-L82

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularFormStatement
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosedStatement
import Definitions.hex_08.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalKaehlerDBasisSmoothSubalgebraStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleEqTopFormsOfFiniteCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.ComplementaryForms
open KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

theorem GlobalTheory.ComplementaryForms.exists_basis_D (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [Algebra.IsSeparable F K] (d : ℕ) (v : Fin d → F)
    (hv : AlgebraicIndependent k v) (hgen : IntermediateField.adjoin k (Set.range v) = ⊤) :
    ∃ b : Module.Basis (Fin d) K Ω[K⁄k], ∀ j, b j = D k K (algebraMap F K (v j)) := by sorry
