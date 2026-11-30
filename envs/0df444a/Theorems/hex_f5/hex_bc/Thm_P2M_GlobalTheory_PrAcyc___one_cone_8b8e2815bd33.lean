-- Prove2me | Theorems.hex_f5.hex_bc.Thm_P2M_GlobalTheory_PrAcyc___one_cone_8b8e2815bd33
-- name    : P2M_GlobalTheory_PrAcyc___one_cone_8b8e2815bd33
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:01.79484+00:00
-- url     : https://prove2.me/theorems/f5bcdf5d-3e7e-5a7e-aea2-af294cbb925d
-- title:
--   P2 M Global Theory Pr Acyc   one cone 8b8e2815bd33: P2 M Global Theory Pr Acyc   one cone 8b8e2815bd33
-- statement:
--   The P2 M Global Theory Pr Acyc   one cone 8b8e2815bd33 construction uses the P2 M Global Theory Pr Acyc   one cone 8b8e2815bd33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L43-L47

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PrAcyc

theorem P2M_GlobalTheory_PrAcyc___one_cone_8b8e2815bd33 {N : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) :
    SimplexCategory.δ 1 ≫ cone a = v0 N := by sorry

alias «GlobalTheory».«PrAcyc».«δ_one_cone» := P2M_GlobalTheory_PrAcyc___one_cone_8b8e2815bd33
