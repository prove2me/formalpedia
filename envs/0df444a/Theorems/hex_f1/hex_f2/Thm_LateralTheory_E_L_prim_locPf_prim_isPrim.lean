-- Prove2me | Theorems.hex_f1.hex_f2.Thm_LateralTheory_E_L_prim_locPf_prim_isPrim
-- name    : LateralTheory.E.L_prim_locPf.prim_isPrim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:07.813589+00:00
-- url     : https://prove2.me/theorems/f1f2649e-90cd-598a-b213-f95fc1f3fb66
-- title:
--   L prim loc Pf: prim is Prim
-- statement:
--   The L prim loc Pf construction uses the prim is Prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L27-L34

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]

theorem LateralTheory.E.L_prim_locPf.prim_isPrim {B : Type} [CommRing B] [IsDomain B] (φ : A →+* B) (ζ : Prim q A) :
    IsPrimitiveRoot (φ ζ.1) q := by sorry
