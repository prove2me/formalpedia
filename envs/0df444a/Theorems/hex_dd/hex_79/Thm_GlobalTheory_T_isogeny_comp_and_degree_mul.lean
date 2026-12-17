-- Prove2me | Theorems.hex_dd.hex_79.Thm_GlobalTheory_T_isogeny_comp_and_degree_mul
-- name    : GlobalTheory.T.isogeny_comp_and_degree_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:27:25.553828+00:00
-- url     : https://prove2.me/theorems/dd79fe4f-db8c-532f-a33e-a711a14d261f
-- title:
--   T: isogeny comp and degree mul
-- statement:
--   The T construction uses the isogeny comp and degree mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyCompAndDegreeMulStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyCompAndDegreeMulStatement.lean#L10-L11

import Mathlib
import Definitions.hex_63.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyCompAndDegreeMul
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_85.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyCompAndDegreeMulStatement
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

theorem GlobalTheory.T.isogeny_comp_and_degree_mul : ∀ (K : Type) [Field K] (A B C : AbVar K) (f : A ⟶ B) (g : B ⟶ C), IsIsogeny f → IsIsogeny g → IsIsogeny (f ≫ g) ∧ deg (f ≫ g) = deg f * deg g := by sorry
