-- Prove2me | Theorems.hex_db.hex_61.Thm_GroundTheory_Automorphic_CuspidalProjection_isCuspidalAt_ccStar
-- name    : GroundTheory.Automorphic.CuspidalProjection.isCuspidalAt_ccStar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:05.528296+00:00
-- url     : https://prove2.me/theorems/db61da28-2400-5d63-8913-2314fbfa0360
-- title:
--   Cuspidal Projection: is Cuspidal At cc Star
-- statement:
--   The Cuspidal Projection construction uses the is Cuspidal At cc Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L161-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L161-L173

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K)]
  [BorelSpace (v.adicCompletion K)]
variable {μ v}

theorem GroundTheory.Automorphic.CuspidalProjection.isCuspidalAt_ccStar {ν : ∀ r : ℕ, Measure (UPos n r → v.adicCompletion K)}
    [∀ r, (ν r).IsAddHaarMeasure] {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ}
    (hf : IsCuspidalAt v ν f) : IsCuspidalAt v ν (ccStar f) := by sorry
