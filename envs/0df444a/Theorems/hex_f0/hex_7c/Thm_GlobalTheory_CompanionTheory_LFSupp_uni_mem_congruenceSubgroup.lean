-- Prove2me | Theorems.hex_f0.hex_7c.Thm_GlobalTheory_CompanionTheory_LFSupp_uni_mem_congruenceSubgroup
-- name    : GlobalTheory.CompanionTheory.LFSupp.uni_mem_congruenceSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:35.920143+00:00
-- url     : https://prove2.me/theorems/f07c45dc-4326-5075-b856-3914485dfa1a
-- title:
--   LFSupp: uni mem congruence Subgroup
-- statement:
--   The LFSupp construction uses the uni mem congruence Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L20-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L20-L42

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSupp
open ValuativeRel NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFSupp.uni_mem_congruenceSubgroup {m : ℕ} {x z : F}
    (hx : valuation F x ≤ valuation F (GLnLocal.uniformizer F : F) ^ m)
    (hz : valuation F z ≤ valuation F (GLnLocal.uniformizer F : F) ^ m) :
    Ad3.uni x 0 z ∈ GLnLocal.congruenceSubgroup F 3 m := by sorry
