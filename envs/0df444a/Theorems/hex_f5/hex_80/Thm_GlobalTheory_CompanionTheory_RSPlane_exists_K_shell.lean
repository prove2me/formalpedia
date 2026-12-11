-- Prove2me | Theorems.hex_f5.hex_80.Thm_GlobalTheory_CompanionTheory_RSPlane_exists_K_shell
-- name    : GlobalTheory.CompanionTheory.RSPlane.exists_K_shell
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:59:44.678694+00:00
-- url     : https://prove2.me/theorems/f5806af0-28ce-59a2-bbb3-ef8f5d4e964f
-- title:
--   RSPlane: exists K shell
-- statement:
--   The RSPlane construction uses the exists K shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L181-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L181-L208

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.exists_K_shell {n : ℤ} {r : Fin 2 → F} (hr : r ∈ shell F n) :
    ∃ κ ∈ integralGL F 2, r = ![0, (tt F n : F)] ᵥ* (κ : Matrix (Fin 2) (Fin 2) F) := by sorry
