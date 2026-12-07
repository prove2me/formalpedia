-- Prove2me | Theorems.hex_de.hex_a1.Thm_GlobalTheory_CompanionTheory_SplitPi_Iwasawa_norm_piS_iwasawa
-- name    : GlobalTheory.CompanionTheory.SplitPi.Iwasawa.norm_piS_iwasawa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:34.659558+00:00
-- url     : https://prove2.me/theorems/dea1b561-ffdb-5c3e-8139-478068093869
-- title:
--   Iwasawa: norm pi S iwasawa
-- statement:
--   The Iwasawa construction uses the norm pi S iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionIwasawaBound.lean#L92-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionIwasawaBound.lean#L92-L126

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
import Definitions.hex_61.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionIwasawaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2 lc)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3.K.GL2LocalData
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPi GlobalTheory.CompanionTheory.SplitPi.Iwasawa
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitPi.Iwasawa.norm_piS_iwasawa (χ : AddChar F Circle) (c₁ : Fˣ →* ℂˣ) (hc₁ : ∀ x, ‖((c₁ x : ℂˣ) : ℂ)‖ = 1)
    (Φ : F × F → ℂ) (x : F) (a z : Fˣ) {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    ‖piS χ c₁ (uni2 x * dg2 a 1 * dg2 z z * k) Φ 0‖ = (modulus (a : F) : ℝ) ^ (1 / 2 : ℝ) *
      ‖rWS χ !![k.val 0 0 / (k.val).det, k.val 0 1 / (k.val).det; k.val 1 0, k.val 1 1] Φ 0‖ := by sorry
