-- Prove2me | Theorems.hex_db.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_CapScal___prod_levs_62446ded3fa1
-- name    : P2M_GlobalTheory_CompanionTheory_CapScal___prod_levs_62446ded3fa1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:27.497882+00:00
-- url     : https://prove2.me/theorems/dba02fba-4cfc-5af1-89f9-8ba185273e6e
-- title:
--   P2 M Global Theory Companion Theory Cap Scal   prod levs 62446ded3fa1: P2 M Global Theory Companion Theory Cap Scal   prod levs 62446ded3fa1
-- statement:
--   The P2 M Global Theory Companion Theory Cap Scal   prod levs 62446ded3fa1 construction uses the P2 M Global Theory Companion Theory Cap Scal   prod levs 62446ded3fa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L526-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L526-L532

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_CapScal___prod_levs_62446ded3fa1 {R : Type} [CommRing R] [Algebra ℂ R] (ι : R →ₐ[ℂ] Module.End ℂ H) (lev : Fin n → ℕ) (g : ℕ → R) :
    ι (∏ j ∈ univ.image lev, g j) = ((levs lev).map fun j => ι (g j)).prod := by sorry

alias «GlobalTheory».«CompanionTheory».«CapScal».«ι_prod_levs» := P2M_GlobalTheory_CompanionTheory_CapScal___prod_levs_62446ded3fa1
