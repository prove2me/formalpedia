-- Prove2me | Theorems.hex_f2.hex_49.Thm_P2M_GlobalTheory_T_finite_setOf_ringHom_comp_eq_of_finite__d1a38839cf4d
-- name    : P2M_GlobalTheory_T_finite_setOf_ringHom_comp_eq_of_finite__d1a38839cf4d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:59.182835+00:00
-- url     : https://prove2.me/theorems/f24996bc-22fd-5d31-861f-e931020cfa00
-- title:
--   P2 M Global Theory T finite set Of ring Hom comp eq of finite  d1a38839cf4d: P2 M Global Theory T finite set Of ring Hom comp eq of finite  d1a38839cf4d
-- statement:
--   The P2 M Global Theory T finite set Of ring Hom comp eq of finite  d1a38839cf4d construction uses the P2 M Global Theory T finite set Of ring Hom comp eq of finite  d1a38839cf4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetOfRingHomCompEqOfFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSetOfRingHomCompEqOfFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_dd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetOfRingHomCompEqOfFinite
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_22.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetOfRingHomCompEqOfFiniteStatement
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_setOf_ringHom_comp_eq_of_finite__d1a38839cf4d : ∀ (A Ω K : Type) [CommRing A] [CommRing Ω] [Field K] (φ : A →+* Ω) (ρ : A →+* K), φ.Finite → Set.Finite {τ : Ω →+* K | τ.comp φ = ρ} := by sorry

alias «GlobalTheory».«T».«finite_setOf_ringHom_comp_eq_of_finite'» := P2M_GlobalTheory_T_finite_setOf_ringHom_comp_eq_of_finite__d1a38839cf4d
