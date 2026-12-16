-- Prove2me | Theorems.hex_fc.hex_26.Thm_GlobalTheory_PolFan_StarLab_starLab_evalZ_of_not
-- name    : GlobalTheory.PolFan.StarLab.starLab_evalZ_of_not
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:10.006284+00:00
-- url     : https://prove2.me/theorems/fc262012-990a-5552-9546-f4681b90bcb5
-- title:
--   Star Lab: star Lab eval Z of not
-- statement:
--   The Star Lab construction uses the star Lab eval Z of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarLabEvalZOfEqOne.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarLabEvalZOfEqOne.lean#L70-L73

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcell
import Definitions.hex_04.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarLabEvalZOfEqOne
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarLab
variable {O : Type} [CommRing O]
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolFan.StarLab.starLab_evalZ_of_not (lab w : InvFun O) [Module O X] [Module.Finite O X] [Module.Projective O X]
    {β : LinearMap.BilinForm ℤ X} (h : ¬ IsCentreRay w X (fun a b => (β a b : ℝ))) :
    (starLab lab w).evalZ β = Real.exp (lab.evalZ β) - 1 := by sorry
