-- Prove2me | Theorems.hex_fa.hex_d8.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_h_sum_left
-- name    : Formalism.L2.SG.Pf.Cnt.DualityBasisChange.h_sum_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:10:01.078267+00:00
-- url     : https://prove2.me/theorems/fad860ef-aa3f-560c-a972-e70120466621
-- title:
--   Duality Basis Change: h sum left
-- statement:
--   The Duality Basis Change construction uses the h sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L27-L31

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_SG_CntLocal_h_sum_left
import Theorems.hex_8e.hex_b4.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_sum_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)

theorem Formalism.L2.SG.Pf.Cnt.DualityBasisChange.h_sum_left {ι : Type} (s : Finset ι) (x : ι → V) (y : V) :
    H.h (∑ i ∈ s, x i) y = ∑ i ∈ s, H.h (x i) y := by sorry
