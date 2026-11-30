-- Prove2me | Theorems.hex_fd.hex_a8.Thm_GlobalTheory_ThA_OrbSq_orbInt_eq
-- name    : GlobalTheory.ThA.OrbSq.orbInt_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:57:34.553398+00:00
-- url     : https://prove2.me/theorems/fda811d8-670e-56aa-afbc-7a441648f709
-- title:
--   Orb Sq: orb Int eq
-- statement:
--   The Orb Sq construction uses the orb Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalSquareEqHilbertSchmidtNormalisedVector.lean#L344-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalSquareEqHilbertSchmidtNormalisedVector.lean#L344-L384

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.OrbJ
variable {k r : ℕ} (L : LocBessel k r) (Bs : B.RealPlaceData k r L.Wp L.Wq)

theorem GlobalTheory.ThA.OrbSq.orbInt_eq {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hS : IsStdOf L μsec Bs) (hc : L.c = cStd)
    {cN : ℝ} (hN : IsRatioN k r cN) {F : B.Mat k r → (L.Wq →L[ℂ] L.Wp)} (hF : ContinuousOn F (B.GV k r))
    {g : B.Mat k r} (hrel : C6.IsRelevant Bs g) {μ : Measure (Mt k r)} (hμ : B.IsHaarOn (C6.Rset g) μ)
    {a : ℝ} (ha : 0 < a) {ν : Measure (PairSp k r)} (hν : IsOrbQuot L g (ENNReal.ofReal a⁻¹ • μ) ν)
    {θ : B.SS k r → ℝ} (hθ : D.IsNormCut Bs g μ θ) :
    OrbInt L F g ν = ((L.κN.toReal * cN) ^ 2 * a) • ∫ p, θ p • D.orbIntegrand Bs g F p ∂Bs.μSS := by sorry
