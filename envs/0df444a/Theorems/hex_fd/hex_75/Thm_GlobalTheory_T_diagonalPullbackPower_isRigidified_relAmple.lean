-- Prove2me | Theorems.hex_fd.hex_75.Thm_GlobalTheory_T_diagonalPullbackPower_isRigidified_relAmple
-- name    : GlobalTheory.T.diagonalPullbackPower_isRigidified_relAmple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:50.831443+00:00
-- url     : https://prove2.me/theorems/fd75cd70-3a65-50be-9689-8e05c8fb1969
-- title:
--   T: diagonal Pullback Power is Rigidified rel Ample
-- statement:
--   The T construction uses the diagonal Pullback Power is Rigidified rel Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalPullbackPowerIsRigidifiedRelAmpleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalPullbackPowerIsRigidifiedRelAmpleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPullbackPowerIsRigidifiedRelAmple
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_81.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPullbackPowerIsRigidifiedRelAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonalPullbackPower_isRigidified_relAmple : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (Q : LB (A ⊗ A).left), QHyp A Q → ∀ (d : ℕ), 0 < d → (diagPow A Q d).IsLB ∧ Out.Rigidified A (diagPow A Q d) ∧ Out.RelAmple A (diagPow A Q d) := by sorry
