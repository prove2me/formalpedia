-- Prove2me | Theorems.hex_e0.hex_c1.Thm_GlobalTheory_isClosedImmersion_pullback_map_of_genericPoint
-- name    : GlobalTheory.isClosedImmersion_pullback_map_of_genericPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:24.993477+00:00
-- url     : https://prove2.me/theorems/e0c15d98-9408-46cc-a603-75547cafcc90
-- title:
--   Global Theory: is Closed Immersion pullback map of generic Point
-- statement:
--   The Global Theory construction uses the is Closed Immersion pullback map of generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackClosedImmersionGenericFibre.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackClosedImmersionGenericFibre.lean#L11-L48

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackClosedImmersionGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.isClosedImmersion_pullback_map_of_genericPoint {W U : Scheme.{0}} [IsIntegral W] {j : U ⟶ W}
    (hj : GlobalTheory.IsGenericPointHom j) {A B : Over W} (u : A ⟶ B) {A' B' : Over U} {a : A'.left ⟶ A.left}
    {b : B'.left ⟶ B.left} (v : A' ⟶ B') (ha : IsPullback a A'.hom A.hom j) (hb : IsPullback b B'.hom B.hom j)
    (hv : v.left ≫ b = a ≫ u.left) (hc : IsClosedImmersion v.left) (k : Type) [Field k] (g : Sp k ⟶ W)
    (hg : g (IsLocalRing.closedPoint k) = genericPoint W) :
    IsClosedImmersion ((Over.pullback g).map u).left := by sorry
