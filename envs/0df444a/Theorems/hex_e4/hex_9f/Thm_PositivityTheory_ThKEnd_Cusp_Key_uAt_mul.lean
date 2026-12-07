-- Prove2me | Theorems.hex_e4.hex_9f.Thm_PositivityTheory_ThKEnd_Cusp_Key_uAt_mul
-- name    : PositivityTheory.ThKEnd.Cusp.Key.uAt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:31:17.702278+00:00
-- url     : https://prove2.me/theorems/e49f141a-74ef-52f0-a620-639a2958ac6c
-- title:
--   Key: u At mul
-- statement:
--   The Key construction uses the u At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L223-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L223-L229

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}

theorem PositivityTheory.ThKEnd.Cusp.Key.uAt_mul {g k : UA σ W.J} (hg : g ∈ UAt σ W (evFin F v)) (hk : k ∈ UAt σ W (evFin F v)) : g * k ∈ UAt σ W (evFin F v) := by sorry
