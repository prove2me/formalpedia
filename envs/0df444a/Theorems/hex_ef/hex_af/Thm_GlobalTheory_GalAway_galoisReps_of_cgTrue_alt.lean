-- Prove2me | Theorems.hex_ef.hex_af.Thm_GlobalTheory_GalAway_galoisReps_of_cgTrue_alt
-- name    : GlobalTheory.GalAway.galoisReps_of_cgTrue_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:28:17.186521+00:00
-- url     : https://prove2.me/theorems/efafe609-33f2-5dec-888e-b484ed8fe242
-- title:
--   Gal Away: galois Reps of cg True alt
-- statement:
--   The Gal Away construction uses the galois Reps of cg True alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/IsPotCrysAtOfMono0.lean#L424-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/IsPotCrysAtOfMono0.lean#L424-L446

import Definitions.hex_29.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_OpenUnr
import Definitions.hex_33.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolCoeffZero
import Definitions.hex_cb.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_TemperedOfTrueCuspidal
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullDegreeLabelForcesTrivialWildInertiaStatement
import Definitions.hex_b3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidalStatement
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisHodgeOfCuspidal
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsOfCgTrue
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalAway
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Pst
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.HeightCounting

theorem GlobalTheory.GalAway.galoisReps_of_cgTrue_alt : ∀ hL : GlobalTheory.Published.LocalLanglandsGL, GlobalTheory.Published.AutomorphicFormsFiniteGL → UpperTheory.GalS.CuspU → ∀ (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut), GlobalTheory.HeightCounting.CGTrue hL D T → UpperTheory.GalS.GaloisRepsN D := by sorry
