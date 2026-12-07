-- Prove2me | Theorems.hex_f8.hex_61.Thm_P2M_PositivityTheory_ThKG_Std_vec_ex__dfb590dd4a27
-- name    : P2M_PositivityTheory_ThKG_Std_vec_ex__dfb590dd4a27
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:30:02.859951+00:00
-- url     : https://prove2.me/theorems/f861b47e-add8-5768-86c1-2fd9b49b73cd
-- title:
--   P2 M Positivity Theory Th KG Std vec ex  dfb590dd4a27: P2 M Positivity Theory Th KG Std vec ex  dfb590dd4a27
-- statement:
--   The P2 M Positivity Theory Th KG Std vec ex  dfb590dd4a27 construction uses the P2 M Positivity Theory Th KG Std vec ex  dfb590dd4a27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/AdelicInclusionMapPlaceSection.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/AdelicInclusionMapPlaceSection.lean#L164-L170

import Definitions.hex_2c.hex_7c.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_LocalSplittingLinearSkew
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_31.hex_3d.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_AdelicInclusionMapPlaceSection
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}

  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)} {b₁ : GL (Fin n₁) (Fv F v)} {c₁ : GL (Fin d₁) (Fv F v)}

theorem P2M_PositivityTheory_ThKG_Std_vec_ex__dfb590dd4a27 (h : IsSec σ t sec) {J J₁ ι sk} (a : PE σ t J J₁ b b₁ ι sk) (hJ : IsUnit (J₁.map t)) (j : Fin n₁) (s s' : Fv F v) :
    ∃ p, At (evFin F v) (incM F ι *ᵥ p) ∧ v1 t b (incM F ι *ᵥ p) = Pi.single (sk j) s ∧
      v2 σ t J b (incM F ι *ᵥ p) = Pi.single (sk j) s' := by sorry

alias «PositivityTheory».«ThKG».«Std».«vec_ex'» := P2M_PositivityTheory_ThKG_Std_vec_ex__dfb590dd4a27
