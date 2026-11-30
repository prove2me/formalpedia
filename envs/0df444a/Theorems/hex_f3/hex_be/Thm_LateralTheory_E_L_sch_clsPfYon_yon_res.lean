-- Prove2me | Theorems.hex_f3.hex_be.Thm_LateralTheory_E_L_sch_clsPfYon_yon_res
-- name    : LateralTheory.E.L_sch_clsPfYon.yon_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:01:17.786903+00:00
-- url     : https://prove2.me/theorems/f3be1cfd-be92-5662-824d-1db5c1ff6d7b
-- title:
--   L sch cls Pf Yon: yon res
-- statement:
--   The L sch cls Pf Yon construction uses the yon res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSchClsPfYon.lean#L50-L55

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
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
open LateralTheory LateralTheory.E LateralTheory.E.L_sch_clsPfYon
variable (R : Type) [CommRing R]

theorem LateralTheory.E.L_sch_clsPfYon.yon_res {G : Shv R} {X : Scheme.{0}} (z : Sec G X) (U : Scheme.{0}) (g : U ⟶ X) :
    Sec.map (yon R G X z) (freeGen R _ U g) = Sec.res g z := by sorry
