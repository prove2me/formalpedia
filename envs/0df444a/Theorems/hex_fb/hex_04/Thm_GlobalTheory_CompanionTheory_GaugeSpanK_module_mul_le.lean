-- Prove2me | Theorems.hex_fb.hex_04.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_module_mul_le
-- name    : GlobalTheory.CompanionTheory.GaugeSpanK.module_mul_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:40.660152+00:00
-- url     : https://prove2.me/theorems/fb04cea1-4cba-5477-9089-8520b7d5bc9c
-- title:
--   Gauge Span K: module mul le
-- statement:
--   The Gauge Span K construction uses the module mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L120-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L120-L141

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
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
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.GaugeSpanK.module_mul_le {B : ℝ} (hB : 0 < B) (a b : IdeleGroup K) (w : InfinitePlace K)
    (hmax : ∀ w' : InfinitePlace K, (1 + ‖(a : 𝔸[K]).1 w'‖) * (1 + ‖(b : 𝔸[K]).1 w'‖) ≤
      (1 + ‖(a : 𝔸[K]).1 w‖) * (1 + ‖(b : 𝔸[K]).1 w‖))
    (ha : (IdeleGroup.ideleModule K a : ℝ) ≤ B * ∏ w : InfinitePlace K, (1 + ‖(a : 𝔸[K]).1 w‖) ^ w.mult)
    (hb : (IdeleGroup.ideleModule K b : ℝ) ≤ B * ∏ w : InfinitePlace K, (1 + ‖(b : 𝔸[K]).1 w‖) ^ w.mult) :
    (IdeleGroup.ideleModule K a : ℝ) * IdeleGroup.ideleModule K b ≤
      B * B * ((1 + ‖(a : 𝔸[K]).1 w‖) * (1 + ‖(b : 𝔸[K]).1 w‖)) ^ ∑ w : InfinitePlace K, w.mult := by sorry
