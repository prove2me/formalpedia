-- Prove2me | Theorems.hex_e9.hex_c0.Thm_LateralTheory_E_FiberCover_fibMap_eq
-- name    : LateralTheory.E.FiberCover.fibMap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:21.858702+00:00
-- url     : https://prove2.me/theorems/e9c04bbd-d7b6-535a-8330-5c056ab40ac9
-- title:
--   Fiber Cover: fib Map eq
-- statement:
--   The Fiber Cover construction uses the fib Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibMapRange.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibMapRange.lean#L9-L13

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_a4.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_FibMapRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.FiberCover
open LateralTheory.E.LineOneCut

theorem LateralTheory.E.FiberCover.fibMap_eq {A : Type} [CommRing A] [IsLocalRing A] {U Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (ι : U ⟶ Z) :
    fibMap p ι = (pullbackRightPullbackFstIso p (cpt A) ι).inv ≫ pullback.snd ι (pullback.fst p (cpt A)) := by sorry
