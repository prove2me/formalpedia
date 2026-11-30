-- Prove2me | Theorems.hex_e8.hex_6e.Thm_LateralTheory_EtaleFoundations_PrimLocExPf_root_prim
-- name    : LateralTheory.EtaleFoundations.PrimLocExPf.root_prim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:42.419703+00:00
-- url     : https://prove2.me/theorems/e86e776b-3a00-521a-a712-60dfc932a74a
-- title:
--   Prim Loc Ex Pf: root prim
-- statement:
--   The Prim Loc Ex Pf construction uses the root prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder.lean#L96-L101

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocExPf

theorem LateralTheory.EtaleFoundations.PrimLocExPf.root_prim (A : Type) [CommRing A] (q : ℕ) (hq : IsUnit (q : A)) :
    IsUnit (q : AdjoinRoot (cyc A q)) ∧
      aeval (AdjoinRoot.root (cyc A q)) (cyclotomic q ℤ) = 0 := by sorry
