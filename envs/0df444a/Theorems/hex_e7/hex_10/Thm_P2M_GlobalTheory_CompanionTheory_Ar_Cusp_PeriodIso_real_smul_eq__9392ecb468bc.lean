-- Prove2me | Theorems.hex_e7.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_real_smul_eq__9392ecb468bc
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_real_smul_eq__9392ecb468bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:03.266127+00:00
-- url     : https://prove2.me/theorems/e7107719-aa7b-5506-869e-3f1ee0f20990
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Period Iso real smul eq  9392ecb468bc: P2 M Global Theory Companion Theory Ar Cusp Period Iso real smul eq  9392ecb468bc
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Period Iso real smul eq  9392ecb468bc construction uses the P2 M Global Theory Companion Theory Ar Cusp Period Iso real smul eq  9392ecb468bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsometryPreservesHermitianAndAction.lean#L25-L27

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_real_smul_eq__9392ecb468bc (r : ℝ) (x : Fin g → ℂ) : r • x = (r : ℂ) • x := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«PeriodIso».«real_smul_eq'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_real_smul_eq__9392ecb468bc
