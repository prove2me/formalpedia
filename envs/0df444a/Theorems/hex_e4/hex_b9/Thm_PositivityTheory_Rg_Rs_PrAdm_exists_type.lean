-- Prove2me | Theorems.hex_e4.hex_b9.Thm_PositivityTheory_Rg_Rs_PrAdm_exists_type
-- name    : PositivityTheory.Rg.Rs.PrAdm.exists_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T21:07:28.950139+00:00
-- url     : https://prove2.me/theorems/e4b9c73a-482b-5c90-bf10-ba658950232e
-- title:
--   Pr Adm: exists type
-- statement:
--   The Pr Adm construction uses the exists type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PPrAdm.lean#L76-L85

import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLevelDecomposition
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CuspRep_LocEx_orbSpan_stable
import Theorems.hex_c5.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Hw_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_6b.hex_fb.Thm_GlobalTheory_HeckeConj_exists_type
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_NormSum_VacMove_MI_sub
import Theorems.hex_84.hex_20.Thm_GlobalTheory_SphJet_JetRel_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth
  GlobalTheory.LevelTypeProj GlobalTheory.PRep GlobalTheory.CuspRep.LocEx
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.PrAdm.exists_type {χ : Sm E N} (hχ : IsAutForm χ) : ∃ L : Subgroup (GL (Fin N) (Af E)),
    IsOpen (L : Set (GL (Fin N) (Af E))) ∧ IsCompact (L : Set (GL (Fin N) (Af E))) ∧
      χ ∈ typePart L (sub (cptRep E N) (orbSpan χ) (orbSpan_stable χ)) := by sorry
