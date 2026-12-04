-- Prove2me | Theorems.hex_f4.hex_24.Thm_GlobalTheory_LamTie_TrueList_chi_unr
-- name    : GlobalTheory.LamTie.TrueList.chi_unr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:17:50.757175+00:00
-- url     : https://prove2.me/theorems/f4248185-f48b-5df4-bf60-aa95c1cfac05
-- title:
--   True List: chi unr
-- statement:
--   The True List construction uses the chi unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwoReadings.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTwoReadings.lean#L120-L131

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_8b.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistBaseCoefficientRingResidueFieldFinite
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_e1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LambdaDataAtSide
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplit
import Definitions.hex_ff.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfield
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwoReadings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.TrueList
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.ToricRational
open GlobalTheory.HeckeGal GlobalTheory.GalChar GlobalTheory.HeightCounting
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂}

theorem GlobalTheory.LamTie.TrueList.chi_unr {Z : LamDat D} (hZ : Z.Ok) (a : Fin D.R.m) {P : HeightOneSpectrum (𝓞 D.host.E)}
    (h : ¬ (below P).asIdeal ∣ cond0 D.host Z.w0) : (Z.chi a).UnrAt P := by sorry
