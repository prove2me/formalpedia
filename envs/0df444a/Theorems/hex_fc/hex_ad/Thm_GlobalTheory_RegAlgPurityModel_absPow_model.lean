-- Prove2me | Theorems.hex_fc.hex_ad.Thm_GlobalTheory_RegAlgPurityModel_absPow_model
-- name    : GlobalTheory.RegAlgPurityModel.absPow_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:25:44.648494+00:00
-- url     : https://prove2.me/theorems/fcade7f4-6eab-5ce3-b969-5caf55df65b7
-- title:
--   Reg Alg Purity Model: abs Pow model
-- statement:
--   The Reg Alg Purity Model construction uses the abs Pow model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L141-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsCohomologicalRankOne.lean#L141-L151

import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegAlgPurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.RegAlgPurityModel.absPow_model (m : ℤ) :
    let π := (CuspSub.triv E le_rfl).twist (GlobalTheory.HeckeGal.Model.absPow E m)
    (CG.mk π).IsRegAlg ∧ (∀ τ : E →+* ℂ, (CG.mk π).infChar ((starRingEnd ℂ).comp τ) =
      ((CG.mk π).infChar τ).map fun z => ((2 * m : ℤ) : ℂ) - z) ∧ IsCohomological π := by sorry
