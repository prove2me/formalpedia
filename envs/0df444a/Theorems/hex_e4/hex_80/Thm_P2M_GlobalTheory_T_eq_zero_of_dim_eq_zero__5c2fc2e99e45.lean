-- Prove2me | Theorems.hex_e4.hex_80.Thm_P2M_GlobalTheory_T_eq_zero_of_dim_eq_zero__5c2fc2e99e45
-- name    : P2M_GlobalTheory_T_eq_zero_of_dim_eq_zero__5c2fc2e99e45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:48:05.844846+00:00
-- url     : https://prove2.me/theorems/e480e391-0590-5078-b5e8-681aaf024526
-- title:
--   P2 M Global Theory T eq zero of dim eq zero  5c2fc2e99e45: P2 M Global Theory T eq zero of dim eq zero  5c2fc2e99e45
-- statement:
--   The P2 M Global Theory T eq zero of dim eq zero  5c2fc2e99e45 construction uses the P2 M Global Theory T eq zero of dim eq zero  5c2fc2e99e45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDimEqZeroStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfDimEqZeroStatement.lean#L10-L11

import Mathlib
import Definitions.hex_54.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDimEqZero
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDimEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_eq_zero_of_dim_eq_zero__5c2fc2e99e45 : ∀ (K : Type) [Field K] (A B : AbVar K), (A.dim = 0 ∨ B.dim = 0) → ∀ f : A ⟶ B, f = 0 := by sorry

alias «GlobalTheory».«T».«eq_zero_of_dim_eq_zero'» := P2M_GlobalTheory_T_eq_zero_of_dim_eq_zero__5c2fc2e99e45
