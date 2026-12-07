-- Prove2me | Theorems.hex_de.hex_80.Thm_P2M_PositivityTheory_ThKG_Std_plane__1e89bc9ebba9
-- name    : P2M_PositivityTheory_ThKG_Std_plane__1e89bc9ebba9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:02.701878+00:00
-- url     : https://prove2.me/theorems/de8010d3-f92d-5470-b58a-fb3315994271
-- title:
--   P2 M Positivity Theory Th KG Std plane  1e89bc9ebba9: P2 M Positivity Theory Th KG Std plane  1e89bc9ebba9
-- statement:
--   The P2 M Positivity Theory Th KG Std plane  1e89bc9ebba9 construction uses the P2 M Positivity Theory Th KG Std plane  1e89bc9ebba9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L68-L72

import Definitions.hex_bf.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ConeVal
import Definitions.hex_81.hex_2b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SmallFSing
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_26.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ResCardAndUniformizer
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
open PositivityTheory.ThK.SplitLoc
attribute [local instance] PositivityTheory.ThKG.Std.measFv
attribute [local instance] PositivityTheory.ThKG.Std.borelFv
attribute [local instance] PositivityTheory.ThKG.Std.scFv
variable {B : Base F E}

theorem P2M_PositivityTheory_ThKG_Std_plane__1e89bc9ebba9 (hσ : IsCMExt F E σ) {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} {j₀ j₁ : Fin n}
    (h : H.IsAdapted σ B X X₁ j₀ j₁) {ε : E} (hJ : ∀ i j, σ (X.J j i) = ε * X.J i j) (hε : ε * ε = 1) (w : B.P) (l : j₀.1 < j₁.1) :
    PE σ (B.τ w) X.J X₁.J (X.bas w) (X₁.bas w) H.ι (skF h.rank j₀ j₁) ∧ PX σ (B.τ w) X.J (X.bas w) H.x H.y j₀ j₁ (B.τ w ε) := by sorry

alias «PositivityTheory».«ThKG».«Std».«plane'» := P2M_PositivityTheory_ThKG_Std_plane__1e89bc9ebba9
