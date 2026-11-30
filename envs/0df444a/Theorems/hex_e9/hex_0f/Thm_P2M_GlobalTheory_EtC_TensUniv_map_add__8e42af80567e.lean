-- Prove2me | Theorems.hex_e9.hex_0f.Thm_P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e
-- name    : P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:24.594763+00:00
-- url     : https://prove2.me/theorems/e90f3fa8-c88b-555f-97d9-b7bbca0d61db
-- title:
--   P2 M Global Theory Et C Tens Univ map add  8e42af80567e: P2 M Global Theory Et C Tens Univ map add  8e42af80567e
-- statement:
--   The P2 M Global Theory Et C Tens Univ map add  8e42af80567e construction uses the P2 M Global Theory Et C Tens Univ map add  8e42af80567e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L121-L122

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := by sorry

alias «GlobalTheory».«EtC».«TensUniv».«map_add'» := P2M_GlobalTheory_EtC_TensUniv_map_add__8e42af80567e
