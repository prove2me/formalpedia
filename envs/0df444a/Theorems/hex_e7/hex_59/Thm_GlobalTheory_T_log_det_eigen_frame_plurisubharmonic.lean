-- Prove2me | Theorems.hex_e7.hex_59.Thm_GlobalTheory_T_log_det_eigen_frame_plurisubharmonic
-- name    : GlobalTheory.T.log_det_eigen_frame_plurisubharmonic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:14:52.328952+00:00
-- url     : https://prove2.me/theorems/e759f96e-e8f3-5143-bb90-6cb337a1f99a
-- title:
--   T: log det eigen frame plurisubharmonic
-- statement:
--   The T construction uses the log det eigen frame plurisubharmonic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEigenFramePlurisubharmonicStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEigenFramePlurisubharmonicStatement.lean#L9-L10

import Mathlib
import Definitions.hex_df.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonic
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ff.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonicStatement
import Theorems.hex_c3.hex_25.Thm_GlobalTheory_CompanionTheory_Relay_log_det_eigen_frame_plurisubharmonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_det_eigen_frame_plurisubharmonic : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (n : ℕ) (U : Set (Fin n → ℂ)) (R : (Fin n → ℂ) → RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ) (b : Ψ → Fin m → (Fin n → ℂ) → Fin g → ℂ), IsOpen U → IsHolFam U R → IsCMFam σ → IsEigFrames U (fun t => (R t).B) σ b → ReciprocityTheory.AnForm.A.IsPsh U (fun t => (R t).logDet (fun τ i => b τ i t)) ∧ ReciprocityTheory.AnForm.A.IsPsh U (fun t => (R t).logDet (fun τ i => b τ i t) + (R t).cuspW σ) ∧ ContinuousOn (fun t => (R t).cuspW σ) U := by sorry
