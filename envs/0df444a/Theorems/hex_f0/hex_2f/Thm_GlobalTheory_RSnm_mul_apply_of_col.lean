-- Prove2me | Theorems.hex_f0.hex_2f.Thm_GlobalTheory_RSnm_mul_apply_of_col
-- name    : GlobalTheory.RSnm.mul_apply_of_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:01:46.676419+00:00
-- url     : https://prove2.me/theorems/f02fa165-4927-5dd4-834c-5d551a6082bd
-- title:
--   RSnm: mul apply of col
-- statement:
--   The RSnm construction uses the mul apply of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L119-L123

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_e4.hex_1c.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mul_apply_of_col
import Theorems.hex_ba.hex_b5.Thm_GroundTheory_Automorphic_FourierWhittaker_blockMat_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_6b.hex_1d.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL


set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GroundTheory.Automorphic.FourierWhittaker (colGL uMat uMat_apply colX colX_apply coe_uGL blockGL blockMat blockMat_apply
  coe_blockGL partialCoeff stepCoeff vecCoeff vecDomain vecMeasure det_uMat)
open GlobalTheory GlobalTheory.RSnm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a n m : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSnm.mul_apply_of_col {R : Type} [CommRing R] {A B : Matrix (Fin n) (Fin n) R} {l : Fin n}
    (hB : ∀ t, B t l = (1 : Matrix (Fin n) (Fin n) R) t l) (i : Fin n) : (A * B) i l = A i l := by sorry
