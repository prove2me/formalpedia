-- Prove2me | Theorems.hex_e2.hex_88.Thm_GlobalTheory_ThA_OrbSq_rootMeas_iff
-- name    : GlobalTheory.ThA.OrbSq.rootMeas_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:21.976381+00:00
-- url     : https://prove2.me/theorems/e288fc4b-5d3f-5076-954e-ccfee6671210
-- title:
--   Orb Sq: root Meas iff
-- statement:
--   The Orb Sq construction uses the root Meas iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalSquareEqHilbertSchmidtNormalisedVector.lean#L173-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalSquareEqHilbertSchmidtNormalisedVector.lean#L173-L220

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
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
variable {k r : ℕ} (L : LocBessel k r) (Bs : B.RealPlaceData k r L.Wp L.Wq)

theorem GlobalTheory.ThA.OrbSq.rootMeas_iff (hz : Bs.z = L.z) (hc : L.c = cStd) (γ : Point ℂ (r + 1)) {g : B.Mat k r}
    (hg : g ∈ B.GV k r) (hZ : Zhat k r Bs.z Bs.z' g = D.ptMatN (sw γ.1) (r + 1)) (hpos : 0 < Gf k r Bs.z Bs.z' g)
    (μ : Measure (Mt k r)) :
    IsRootMeas L γ g μ ↔ μ = ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) • D.muR Bs g (permOf γ) := by sorry
