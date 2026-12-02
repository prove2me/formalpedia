-- Prove2me | Theorems.hex_f2.hex_58.Thm_LateralTheory_E_ZariskiLocalCech_eqv_iso
-- name    : LateralTheory.E.ZariskiLocalCech.eqv_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:20.312062+00:00
-- url     : https://prove2.me/theorems/f258f664-7162-52d2-a8f8-facd2a6930b7
-- title:
--   Zariski Local Cech: eqv iso
-- statement:
--   The Zariski Local Cech construction uses the eqv iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L21-L26

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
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
open LateralTheory LateralTheory.E LateralTheory.E.ZariskiLocalCech
variable {R : Type} [CommRing R] {F : Shv R}

theorem LateralTheory.E.ZariskiLocalCech.eqv_iso {E E' : Spc} (f : E ⟶ E') [IsIso f] : Eqv R f F := by sorry
