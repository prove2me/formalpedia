-- Prove2me | Theorems.hex_dd.hex_8d.Thm_GlobalTheory_RealPlaceCompare_exists_chart
-- name    : GlobalTheory.RealPlaceCompare.exists_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:32:50.490682+00:00
-- url     : https://prove2.me/theorems/dd8db90b-614e-511a-9b33-8e9561cb03a2
-- title:
--   Real Place Compare: exists chart
-- statement:
--   The Real Place Compare construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L134-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L134-L249

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.RealPlaceCompare.exists_chart (j : Fin P ⊕ Fin Q) : ∃ fib : ℝ → Measure (PerpendicularEmbedding.Sp P Q),
    (∀ t, fib t (PerpendicularEmbedding.qf ⁻¹' {t} ∩ {x | x ≠ 0})ᶜ = 0) ∧
    (∀ φ : PerpendicularEmbedding.Sp P Q → ℝ≥0∞, Measurable φ → Measurable (fun t => ∫⁻ x, φ x ∂(fib t)) ∧
      ∫⁻ x, ENNReal.ofReal (rho j x) * φ x = ∫⁻ t, ∫⁻ x, φ x ∂(fib t)) ∧
    (∀ φ : PerpendicularEmbedding.Sp P Q → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ {x | x ≠ 0} →
      (∀ t, Integrable φ (fib t)) ∧ Continuous (fun t => ∫ x, φ x ∂(fib t))) := by sorry
