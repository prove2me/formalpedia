-- Prove2me | Theorems.hex_df.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_TBij_exists_symp
-- name    : PositivityTheory.SiegelWeilFormula.TBij.exists_symp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:09:06.933328+00:00
-- url     : https://prove2.me/theorems/dffd4c59-f122-5cd6-9641-88a899d5973e
-- title:
--   TBij: exists symp
-- statement:
--   The TBij construction uses the exists symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L30-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L30-L87

import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open scoped Matrix TensorProduct
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.TBij.exists_symp {κ : Type} [Fintype κ] [DecidableEq κ] {W : Type} [AddCommGroup W] [Module (AF F) W]
    (e₁ : W ≃ₗ[AF F] (κ → AF F) × (κ → AF F)) (e₂ : W →ₗ[AF F] (κ → AF F) × (κ → AF F))
    (hom : ∀ w w', om (e₂ w) (e₂ w') = om (e₁ w) (e₁ w'))
    (hrat : ∀ w : W, (∃ y z : κ → F, e₁ w = ratV y z) → ∃ y z : κ → F, e₂ w = ratV y z) :
    ∃ a : Matrix (κ ⊕ κ) (κ ⊕ κ) F, aᵀ * jj κ F * a = jj κ F ∧
      ∀ w, e₂ w = act (a.map (algebraMap F (AF F))) (e₁ w) := by sorry
