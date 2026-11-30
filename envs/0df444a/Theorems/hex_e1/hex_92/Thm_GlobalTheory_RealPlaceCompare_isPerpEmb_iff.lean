-- Prove2me | Theorems.hex_e1.hex_92.Thm_GlobalTheory_RealPlaceCompare_isPerpEmb_iff
-- name    : GlobalTheory.RealPlaceCompare.isPerpEmb_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:23:45.455121+00:00
-- url     : https://prove2.me/theorems/e1921301-aace-5ea9-b2ba-d296afe2c964
-- title:
--   Real Place Compare: is Perp Emb iff
-- statement:
--   The Real Place Compare construction uses the is Perp Emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasurePreservingGlue.lean#L44-L47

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

theorem GlobalTheory.RealPlaceCompare.isPerpEmb_iff (x₀ : PerpendicularEmbedding.Sp P Q) (A : PerpendicularEmbedding.Sp P' Q' →ₗ[ℂ] PerpendicularEmbedding.Sp P Q)
    (j : UpqT P' Q' → UpqT P Q) :
    PerpendicularEmbedding.IsPerpEmb x₀ (LinearMap.toMatrix' A) j ↔ ActionCoordinates.IsPerpFrame x₀ A j := by sorry
