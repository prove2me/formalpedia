-- Prove2me | Theorems.hex_f7.hex_49.Thm_GlobalTheory_CompanionTheory_CapScal_polyTop
-- name    : GlobalTheory.CompanionTheory.CapScal.polyTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:29.243312+00:00
-- url     : https://prove2.me/theorems/f7491108-3e04-553b-bbc6-450dfad58fec
-- title:
--   Cap Scal: poly Top
-- statement:
--   The Cap Scal construction uses the poly Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L355-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L355-L390

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff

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

theorem GlobalTheory.CompanionTheory.CapScal.polyTop {n : ℕ} (L : Fin n → ℝ) (hL : StrictAnti L) (lev : Fin n → ℕ) (hlev : Monotone lev)
    {B : Type} [CommRing B] [Algebra ℂ B] (Q Q' : ℕ → B[X])
    (hm : ∀ j ∈ univ.image lev, (Q j).Monic ∧ (Q j).natDegree = (blk lev j).card)
    (hm' : ∀ j ∈ univ.image lev, (Q' j).Monic ∧ (Q' j).natDegree = (blk lev j).card)
    (hp : ∏ j ∈ univ.image lev, Q j = ∏ a, (X + C (algebraMap ℂ B (L a : ℂ))))
    (hp' : ∏ j ∈ univ.image lev, Q' j = ∏ a, (X + C (algebraMap ℂ B (L a : ℂ))))
    (ht : ∀ j ∈ univ.image lev, (Q j).coeff ((blk lev j).card - 1) + (Q' j).coeff ((blk lev j).card - 1) =
      algebraMap ℂ B (2 * ∑ a ∈ blk lev j, (L a : ℂ))) :
    ∀ j ∈ univ.image lev, Q j = ∏ a ∈ blk lev j, (X + C (algebraMap ℂ B (L a : ℂ))) := by sorry
