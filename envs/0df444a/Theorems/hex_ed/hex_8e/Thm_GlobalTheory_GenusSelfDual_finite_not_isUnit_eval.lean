-- Prove2me | Theorems.hex_ed.hex_8e.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_eval
-- name    : GlobalTheory.GenusSelfDual.finite_not_isUnit_eval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:04:59.957638+00:00
-- url     : https://prove2.me/theorems/ed8ea67f-8ef6-5da3-b30e-110efcb7d158
-- title:
--   Genus Self Dual: finite not is Unit eval
-- statement:
--   The Genus Self Dual construction uses the finite not is Unit eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L160-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FiniteNotIsUnitOneAddSmul.lean#L160-L175

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.GenusSelfDual.finite_not_isUnit_eval {K A : Type*} [Field K] [CommRing A] [IsArtinianRing A] (φ : K →+* A) (f : A[X])
    (hf : f.eval 0 = 1) : {x : K | ¬ IsUnit (f.eval (φ x))}.Finite := by sorry
