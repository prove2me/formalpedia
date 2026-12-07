-- Prove2me | Theorems.hex_dd.hex_7f.Thm_GlobalTheory_CompanionTheory_RsWhittaker_fundamentalSet_subset_box
-- name    : GlobalTheory.CompanionTheory.RsWhittaker.fundamentalSet_subset_box
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:20.952478+00:00
-- url     : https://prove2.me/theorems/dd7fab4f-3b30-5e76-89a8-cc883aaea03e
-- title:
--   Rs Whittaker: fundamental Set subset box
-- statement:
--   The Rs Whittaker construction uses the fundamental Set subset box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftWhittakerExpansion.lean#L96-L98

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ

theorem GlobalTheory.CompanionTheory.RsWhittaker.fundamentalSet_subset_box : fundamentalSet ℚ ⊆ (closure (fundamentalSetInfinite ℚ) ×ˢ
    (integralFiniteAdeles (𝓞 ℚ) ℚ : Set 𝔸f) : Set 𝔸[ℚ]) := by sorry
