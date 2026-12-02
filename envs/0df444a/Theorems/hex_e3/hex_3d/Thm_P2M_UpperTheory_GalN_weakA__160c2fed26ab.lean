-- Prove2me | Theorems.hex_e3.hex_3d.Thm_P2M_UpperTheory_GalN_weakA__160c2fed26ab
-- name    : P2M_UpperTheory_GalN_weakA__160c2fed26ab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:10.617645+00:00
-- url     : https://prove2.me/theorems/e33d1842-1f34-5e80-a9fb-efd697b590df
-- title:
--   P2 M Upper Theory Gal N weak A  160c2fed26ab: P2 M Upper Theory Gal N weak A  160c2fed26ab
-- statement:
--   The P2 M Upper Theory Gal N weak A  160c2fed26ab construction uses the P2 M Upper Theory Gal N weak A  160c2fed26ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L218-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/AdmissibleTemperedUnramified.lean#L218-L218

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)
variable {N A}

theorem P2M_UpperTheory_GalN_weakA__160c2fed26ab (h : AutomorphicGaloisAdmissible N A) : AutomorphicGaloisAdmissible N A := by sorry

alias «UpperTheory».«GalN».«weakA'» := P2M_UpperTheory_GalN_weakA__160c2fed26ab
