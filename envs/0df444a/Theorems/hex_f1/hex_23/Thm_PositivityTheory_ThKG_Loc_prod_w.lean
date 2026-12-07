-- Prove2me | Theorems.hex_f1.hex_23.Thm_PositivityTheory_ThKG_Loc_prod_w
-- name    : PositivityTheory.ThKG.Loc.prod_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:43.187651+00:00
-- url     : https://prove2.me/theorems/f123b29d-deca-5f65-a0a2-8b48fea3208f
-- title:
--   Loc: prod w
-- statement:
--   The Loc construction uses the prod w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L44-L49

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {B : Base F E}

theorem PositivityTheory.ThKG.Loc.prod_w {T₀ T : Finset (Pl F)} (h : T₀ ⊆ T) (w u : Pl F → ℂ) :
    ∏ v ∈ T, (if v ∈ T₀ then w v else u v) = (∏ v ∈ T₀, w v) * ∏ v ∈ T \ T₀, u v := by sorry
