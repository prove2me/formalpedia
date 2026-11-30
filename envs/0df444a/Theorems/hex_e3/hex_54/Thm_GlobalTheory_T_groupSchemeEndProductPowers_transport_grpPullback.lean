-- Prove2me | Theorems.hex_e3.hex_54.Thm_GlobalTheory_T_groupSchemeEndProductPowers_transport_grpPullback
-- name    : GlobalTheory.T.groupSchemeEndProductPowers_transport_grpPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:49:58.583224+00:00
-- url     : https://prove2.me/theorems/e354a4d6-697a-54b3-8061-956b8ad969ae
-- title:
--   T: group Scheme End Product Powers transport grp Pullback
-- statement:
--   The T construction uses the group Scheme End Product Powers transport grp Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeEndProductPowersTransportGrpPullbackStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeEndProductPowersTransportGrpPullbackStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ce.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeEndProductPowersTransportGrpPullback
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_0c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeEndProductPowersTransportGrpPullbackStatement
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

theorem GlobalTheory.T.groupSchemeEndProductPowers_transport_grpPullback : ∀ (S S' : Scheme.{0}) (t : S' ⟶ S) (A : Over S) [GrpObj A] [IsCommMonObj A] (A' : Over S') [GrpObj A'] [IsCommMonObj A'] (φ : A'.left ⟶ A.left), IsGrpPullback A' A t φ → ∀ (r : ℕ) (g : Fin r → (A' ⟶ A')) (f : Fin r → (A ⟶ A)) (c : Fin r → ℤ), (∀ k, (g k).left ≫ φ = φ ≫ (f k).left) → (∏ k, g k ^ c k).left ≫ φ = φ ≫ (∏ k, f k ^ c k).left := by sorry
