-- Prove2me | Theorems.hex_f5.hex_23.Thm_GlobalTheory_T_exists_unit_killing_square_tripleFibreCocycle_mulTwo
-- name    : GlobalTheory.T.exists_unit_killing_square_tripleFibreCocycle_mulTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:44:29.548059+00:00
-- url     : https://prove2.me/theorems/f5236a63-e804-54ca-90c8-0830dd1746ad
-- title:
--   T: exists unit killing square triple Fibre Cocycle mul Two
-- statement:
--   The T construction uses the exists unit killing square triple Fibre Cocycle mul Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement.lean#L11-L12

import Mathlib
import Definitions.hex_21.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwo
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_unit_killing_square_tripleFibreCocycle_mulTwo : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → IsFinite ((𝟙 A) ^ 2 : A ⟶ A).left → ∀ D : Γ(Triple ((𝟙 A) ^ 2 : A ⟶ A).left, ⊤)ˣ, TriCocycle ((𝟙 A) ^ 2 : A ⟶ A).left D → ∃ u, KillsSq ((𝟙 A) ^ 2 : A ⟶ A).left D u := by sorry
