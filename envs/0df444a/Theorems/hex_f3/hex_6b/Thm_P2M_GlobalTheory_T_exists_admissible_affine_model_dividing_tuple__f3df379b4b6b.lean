-- Prove2me | Theorems.hex_f3.hex_6b.Thm_P2M_GlobalTheory_T_exists_admissible_affine_model_dividing_tuple__f3df379b4b6b
-- name    : P2M_GlobalTheory_T_exists_admissible_affine_model_dividing_tuple__f3df379b4b6b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:23.082152+00:00
-- url     : https://prove2.me/theorems/f36b98ba-347f-5bf0-aa0f-7eba97785018
-- title:
--   P2 M Global Theory T exists admissible affine model dividing tuple  f3df379b4b6b: P2 M Global Theory T exists admissible affine model dividing tuple  f3df379b4b6b
-- statement:
--   The P2 M Global Theory T exists admissible affine model dividing tuple  f3df379b4b6b construction uses the P2 M Global Theory T exists admissible affine model dividing tuple  f3df379b4b6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdmissibleAffineModelDividingTupleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdmissibleAffineModelDividingTupleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTuple
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTupleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_admissible_affine_model_dividing_tuple__f3df379b4b6b : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (J₀ : Type) [Fintype J₀] (t₀ : J₀ → Ω), (∃ i, t₀ i ≠ 0) → Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j : S.Gam × J₀, x = S.th j.1 * t₀ j.2 / (S.th i.1 * t₀ i.2)})) Ω → ∃ (M : RatModel o Ω) (U₀ : M.Z.Opens), S.admitted M U₀ ∧ IsAffineOpen U₀ ∧ M.HasDiv t₀ := by sorry

alias «GlobalTheory».«T».«exists_admissible_affine_model_dividing_tuple'» := P2M_GlobalTheory_T_exists_admissible_affine_model_dividing_tuple__f3df379b4b6b
