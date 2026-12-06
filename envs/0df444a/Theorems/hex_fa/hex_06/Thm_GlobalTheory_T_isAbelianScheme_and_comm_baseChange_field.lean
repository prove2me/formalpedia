-- Prove2me | Theorems.hex_fa.hex_06.Thm_GlobalTheory_T_isAbelianScheme_and_comm_baseChange_field
-- name    : GlobalTheory.T.isAbelianScheme_and_comm_baseChange_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:07:07.497213+00:00
-- url     : https://prove2.me/theorems/fa06ef61-eb5f-55f2-b15f-f906509f2cf9
-- title:
--   T: is Abelian Scheme and comm base Change field
-- statement:
--   The T construction uses the is Abelian Scheme and comm base Change field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeBaseChangeFieldAndCommStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeBaseChangeFieldAndCommStatement.lean#L10-L11

import Mathlib
import Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndComm
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_e7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isAbelianScheme_and_comm_baseChange_field : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → IsAbelianScheme ((Over.pullback (spMap (algebraMap K L))).obj A) ∧ IsCommMonObj ((Over.pullback (spMap (algebraMap K L))).obj A) := by sorry
