-- Prove2me | Theorems.hex_e4.hex_40.Thm_PositivityTheory_ThKEnd_Grp_UnipGood_integrable
-- name    : PositivityTheory.ThKEnd.Grp.UnipGood.integrable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:07.463334+00:00
-- url     : https://prove2.me/theorems/e44010fd-fe7e-55b5-bc60-c8978e5455a4
-- title:
--   Unip Good: integrable
-- statement:
--   The Unip Good construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/ExistsAbsGt.lean#L63-L73

import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}

theorem PositivityTheory.ThKEnd.Grp.UnipGood.integrable {N : Subgroup (UA σ W.J)} (hN : UnipGood N) {μ : Measure N} {𝓕 : Set N} (hμ : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain ((ratU σ W.J).subgroupOf N) 𝓕 μ) {f : UA σ W.J → ℂ} (hf : IsAut f) (h : UA σ W.J) :
    IntegrableOn (fun u : N => f (u.1 * h)) 𝓕 μ := by sorry
