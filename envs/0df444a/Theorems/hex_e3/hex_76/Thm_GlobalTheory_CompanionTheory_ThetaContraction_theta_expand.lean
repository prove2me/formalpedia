-- Prove2me | Theorems.hex_e3.hex_76.Thm_GlobalTheory_CompanionTheory_ThetaContraction_theta_expand
-- name    : GlobalTheory.CompanionTheory.ThetaContraction.theta_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:01:00.499476+00:00
-- url     : https://prove2.me/theorems/e3768836-68cc-5ced-922d-ab20cf38e802
-- title:
--   Theta Contraction: theta expand
-- statement:
--   The Theta Contraction construction uses the theta expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaGLMemIwGL.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaGLMemIwGL.lean#L32-L57

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_49.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriContractionHolds
import Definitions.hex_c2.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriContraction
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_50.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaGLMemIwGL
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel
open GlobalTheory.CompanionTheory.TwContraction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaContraction
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ThetaContraction.theta_expand (c : F →+* F) (p : GL (Fin n) F) (T : Matrix (Fin n) (Fin n) F)
    (hP : (p : Matrix (Fin n) (Fin n) F) = 1 + T) (i l : Fin n) :
    (GlobalTheory.CuspRep.thetaGL n c p).val i l = (1 : Matrix (Fin n) (Fin n) F) i l -
      sg F i l * c (T l.rev i.rev) +
      sg F i l * c ((T * T * ((p⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) l.rev i.rev) := by sorry
