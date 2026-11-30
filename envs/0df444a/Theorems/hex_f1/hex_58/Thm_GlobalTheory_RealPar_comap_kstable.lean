-- Prove2me | Theorems.hex_f1.hex_58.Thm_GlobalTheory_RealPar_comap_kstable
-- name    : GlobalTheory.RealPar.comap_kstable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:03:42.562134+00:00
-- url     : https://prove2.me/theorems/f158f62e-700a-5c5e-b3b9-d4eff6475b44
-- title:
--   Real Par: comap kstable
-- statement:
--   The Real Par construction uses the comap kstable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RhoCompactTwiceEqOfSignBlockOrdered.lean#L350-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RhoCompactTwiceEqOfSignBlockOrdered.lean#L350-L358

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVectorStatement
import Definitions.hex_2d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLieStatement
import Definitions.hex_bb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDimStatement
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelowStatement
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitaryStatement
import Definitions.hex_6d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrableStatement
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroupStatement
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar
variable {p q n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}
variable {T : GrpData p q} (R : DSRep T) {σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)}

theorem GlobalTheory.RealPar.comap_kstable (h : BlockOrd e ε) (hσ : Factors R.U e σ) {S : Submodule ℂ R.U.H} (hf : FiniteDimensional ℂ S)
    (hS : IsKStableOn ε σ S) : FiniteDimensional ℂ (S.comap R.ι) ∧ (S.comap R.ι).map R.ι = S ∧
      KStable R.HK.act (S.comap R.ι) := by sorry
