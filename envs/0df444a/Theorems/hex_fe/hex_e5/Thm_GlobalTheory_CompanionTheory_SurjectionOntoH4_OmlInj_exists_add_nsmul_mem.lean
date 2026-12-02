-- Prove2me | Theorems.hex_fe.hex_e5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_OmlInj_exists_add_nsmul_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj.exists_add_nsmul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:01.018156+00:00
-- url     : https://prove2.me/theorems/fee51964-9445-5eed-a0d7-8088583861cd
-- title:
--   Oml Inj: exists add nsmul mem
-- statement:
--   The Oml Inj construction uses the exists add nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjective.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjective.lean#L24-L36

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_3d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerFreeConeRingStatement
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_a5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjective
import Theorems.hex_95.hex_20.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_FreeOm_exists_add_nsmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj
open scoped TensorProduct
open GlobalTheory.TopForm

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj.exists_add_nsmul_mem {n d : ℕ} (S : Finset (Fin d)) (g : Gam n d) :
    ∃ N : ℕ, g + N • allE n d ∈ (cone S : AddSubmonoid (Gam n d)) := by sorry
