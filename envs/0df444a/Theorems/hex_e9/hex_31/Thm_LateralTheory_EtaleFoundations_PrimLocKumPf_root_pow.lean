-- Prove2me | Theorems.hex_e9.hex_31.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_root_pow
-- name    : LateralTheory.EtaleFoundations.PrimLocKumPf.root_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:31:33.073668+00:00
-- url     : https://prove2.me/theorems/e931b538-da54-5a8e-974f-b883bf16f1bb
-- title:
--   Prim Loc Kum Pf: root pow
-- statement:
--   The Prim Loc Kum Pf construction uses the root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L16-L21

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocKumPf

theorem LateralTheory.EtaleFoundations.PrimLocKumPf.root_pow {A : Type} [CommRing A] (q : ℕ) (u : A) :
    AdjoinRoot.root (kpol q u) ^ q = algebraMap A (AdjoinRoot (kpol q u)) u := by sorry
