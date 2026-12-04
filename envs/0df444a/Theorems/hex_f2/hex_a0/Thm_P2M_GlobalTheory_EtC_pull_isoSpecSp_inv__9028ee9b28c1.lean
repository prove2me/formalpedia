-- Prove2me | Theorems.hex_f2.hex_a0.Thm_P2M_GlobalTheory_EtC_pull_isoSpecSp_inv__9028ee9b28c1
-- name    : P2M_GlobalTheory_EtC_pull_isoSpecSp_inv__9028ee9b28c1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:45.175351+00:00
-- url     : https://prove2.me/theorems/f2a0f194-1f85-563d-8c3f-30ecb34f7a8c
-- title:
--   P2 M Global Theory Et C pull iso Spec Sp inv  9028ee9b28c1: P2 M Global Theory Et C pull iso Spec Sp inv  9028ee9b28c1
-- statement:
--   The P2 M Global Theory Et C pull iso Spec Sp inv  9028ee9b28c1 construction uses the P2 M Global Theory Et C pull iso Spec Sp inv  9028ee9b28c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimit.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousCofilteredAffineLimit.lean#L16-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFilteredColimitRingsFinitaryStatement
import Definitions.hex_95.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousCofilteredAffineLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_pull_isoSpecSp_inv__9028ee9b28c1 (R : Type) [CommRing R] (F : Shv R) (n : ℤ) (X : Scheme.{0}) [IsAffine X]
    (x : H R (sp Γ(X, ⊤)) F n) : pull R (sch.map X.isoSpec.inv) F n (pull R (isoSpecSp X) F n x) = x := by sorry

alias «GlobalTheory».«EtC».«pull_isoSpecSp_inv'» := P2M_GlobalTheory_EtC_pull_isoSpecSp_inv__9028ee9b28c1
