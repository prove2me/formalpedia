-- Prove2me | Theorems.hex_dd.hex_b3.Thm_GlobalTheory_CompanionTheory_GJTwo_PhkS_continuous_row
-- name    : GlobalTheory.CompanionTheory.GJTwo.PhkS.continuous_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:11.3975+00:00
-- url     : https://prove2.me/theorems/ddb3a712-83e9-5425-8b60-91adc6310c39
-- title:
--   Phk S: continuous row
-- statement:
--   The Phk S construction uses the continuous row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L79-L81

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GJTwo.PhkS.continuous_row (i : Fin 2) :
    Continuous fun X : Matrix (Fin 2) (Fin 2) F => (fun j => X i j : Fin 2 → F) := by sorry
