-- Prove2me | Theorems.hex_ed.hex_75.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_kpol_monic
-- name    : LateralTheory.EtaleFoundations.PrimLocKumPf.kpol_monic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:31:34.52095+00:00
-- url     : https://prove2.me/theorems/ed757bc1-face-5e11-9ddb-492777394489
-- title:
--   Prim Loc Kum Pf: kpol monic
-- statement:
--   The Prim Loc Kum Pf construction uses the kpol monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L9-L10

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

theorem LateralTheory.EtaleFoundations.PrimLocKumPf.kpol_monic {A : Type} [CommRing A] (q : ℕ) [NeZero q] (u : A) : (kpol q u).Monic := by sorry
