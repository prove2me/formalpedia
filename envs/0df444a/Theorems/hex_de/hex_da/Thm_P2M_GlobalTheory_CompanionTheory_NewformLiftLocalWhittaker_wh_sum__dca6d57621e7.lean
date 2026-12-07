-- Prove2me | Theorems.hex_de.hex_da.Thm_P2M_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_wh_sum__dca6d57621e7
-- name    : P2M_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_wh_sum__dca6d57621e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:22.223834+00:00
-- url     : https://prove2.me/theorems/deda78e1-0a2f-5c4a-ba6a-1aaea119beaa
-- title:
--   P2 M Global Theory Companion Theory Newform Lift Local Whittaker wh sum  dca6d57621e7: P2 M Global Theory Companion Theory Newform Lift Local Whittaker wh sum  dca6d57621e7
-- statement:
--   The P2 M Global Theory Companion Theory Newform Lift Local Whittaker wh sum  dca6d57621e7 construction uses the P2 M Global Theory Companion Theory Newform Lift Local Whittaker wh sum  dca6d57621e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLocalWhittaker.lean#L179-L187

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_93.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLocalWhittaker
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftLocalWhittaker
open Ad3 Ad3.R

theorem P2M_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_wh_sum__dca6d57621e7 {φ : G2 → ℂ} (hφ : Continuous φ) {ι : Type} (S : Finset ι) (G : ι → G2) {G' G₀ : G2} {c : ℂ}
    (h : ∀ t : 𝔸[ℚ], ∑ b ∈ S, φ (uni2 t * G b) + φ (uni2 t * G') = c * φ (uni2 t * G₀)) :
    ∑ b ∈ S, Wh φ (G b) + Wh φ G' = c * Wh φ G₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«NewformLiftLocalWhittaker».«wh_sum'» := P2M_GlobalTheory_CompanionTheory_NewformLiftLocalWhittaker_wh_sum__dca6d57621e7
