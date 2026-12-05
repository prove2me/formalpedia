-- Prove2me | Theorems.hex_fe.hex_44.Thm_GlobalTheory_SignatureAddition_coords_gram
-- name    : GlobalTheory.SignatureAddition.coords_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:57:35.671079+00:00
-- url     : https://prove2.me/theorems/fe441d36-e033-513b-93f7-5832ac3e7fca
-- title:
--   Signature Addition: coords gram
-- statement:
--   The Signature Addition construction uses the coords gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSpaceAddSignatureExists.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSpaceAddSignatureExists.lean#L21-L26

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpaceAddSignatureExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.SignatureAddition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.SignatureAddition.coords_gram (B : HSpace E) (x y : B.V) :
    ∑ l, (∑ k, star (B.frame.repr x k) * B.gram k l) * B.frame.repr y l = B.hT x y := by sorry
