-- Prove2me | Theorems.hex_de.hex_10.Thm_LateralTheory_E_StdCoverPf_key
-- name    : LateralTheory.E.StdCoverPf.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:00.982734+00:00
-- url     : https://prove2.me/theorems/de10ccb3-4867-5b00-be09-51f8c6d00dd8
-- title:
--   Std Cover Pf: key
-- statement:
--   The Std Cover Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L45-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean#L45-L90

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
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
open LateralTheory LateralTheory.E LateralTheory.E.StdCoverPf

theorem LateralTheory.E.StdCoverPf.key (R : Type) [CommRing R] (S : Type) [CommRing S] (f g : S) (hfg : Ideal.span {f, g} = ⊤) {G : Shv R}
    (u v : (free R).obj (yoneda.obj (Spec (CommRingCat.of S))) ⟶ G)
    (hb : ∀ b, (free R).map (yoneda.map (ι f g b)) ≫ u = (free R).map (yoneda.map (ι f g b)) ≫ v) : u = v := by sorry
