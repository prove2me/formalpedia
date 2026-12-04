-- Prove2me | Theorems.hex_e2.hex_f0.Thm_GlobalTheory_BigInt_dvd_iff
-- name    : GlobalTheory.BigInt.dvd_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:44:53.505051+00:00
-- url     : https://prove2.me/theorems/e2f01ceb-21d9-5b66-985e-4c54c9e54c5b
-- title:
--   Big Int: dvd iff
-- statement:
--   The Big Int construction uses the dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntegersCompletion.lean#L35-L46

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {C : Type} [NormedField C] [IsUltrametricDist C]
variable {F : Subfield C}

theorem GlobalTheory.BigInt.dvd_iff {x y : ints F} : y ∣ x ↔ ‖(x : C)‖ ≤ ‖(y : C)‖ := by sorry
