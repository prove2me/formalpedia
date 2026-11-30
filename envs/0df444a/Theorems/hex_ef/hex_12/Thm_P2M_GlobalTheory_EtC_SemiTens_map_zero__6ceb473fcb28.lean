-- Prove2me | Theorems.hex_ef.hex_12.Thm_P2M_GlobalTheory_EtC_SemiTens_map_zero__6ceb473fcb28
-- name    : P2M_GlobalTheory_EtC_SemiTens_map_zero__6ceb473fcb28
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:51.239668+00:00
-- url     : https://prove2.me/theorems/ef12898a-a52b-5849-94ce-2972980c448f
-- title:
--   P2 M Global Theory Et C Semi Tens map zero  6ceb473fcb28: P2 M Global Theory Et C Semi Tens map zero  6ceb473fcb28
-- statement:
--   The P2 M Global Theory Et C Semi Tens map zero  6ceb473fcb28 construction uses the P2 M Global Theory Et C Semi Tens map zero  6ceb473fcb28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiMapOfTensorPairing.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiMapOfTensorPairing.lean#L19-L25

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_f3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiMapOfTensorPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SemiTens

theorem P2M_GlobalTheory_EtC_SemiTens_map_zero__6ceb473fcb28 {R : Type} [CommRing R] {F G : Shv R} {U : Scheme.{0}} (z : Sec F U) :
    Sec.map (0 : F ⟶ G) z = 0 := by sorry

alias «GlobalTheory».«EtC».«SemiTens».«map_zero'» := P2M_GlobalTheory_EtC_SemiTens_map_zero__6ceb473fcb28
