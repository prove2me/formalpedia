-- Prove2me | Theorems.hex_f7.hex_4f.Thm_LateralTheory_E_CechSigmaProof_eqv_of_comp_right
-- name    : LateralTheory.E.CechSigmaProof.eqv_of_comp_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:36.570274+00:00
-- url     : https://prove2.me/theorems/f74f9cd9-f183-5052-a1b4-f92ad583014a
-- title:
--   Cech Sigma Proof: eqv of comp right
-- statement:
--   The Cech Sigma Proof construction uses the eqv of comp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L66-L71

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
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
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
variable {R : Type} [CommRing R] {F : Shv R}

theorem LateralTheory.E.CechSigmaProof.eqv_of_comp_right {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} (hg : Eqv R g F) (hfg : Eqv R (f ≫ g) F) :
    Eqv R f F := by sorry
