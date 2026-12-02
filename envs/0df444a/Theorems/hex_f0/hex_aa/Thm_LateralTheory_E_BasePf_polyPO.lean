-- Prove2me | Theorems.hex_f0.hex_aa.Thm_LateralTheory_E_BasePf_polyPO
-- name    : LateralTheory.E.BasePf.polyPO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:09.022768+00:00
-- url     : https://prove2.me/theorems/f0aa42aa-b26d-592d-adb0-1d9346505bb9
-- title:
--   Base Pf: poly PO
-- statement:
--   The Base Pf construction uses the poly PO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BasePf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BasePf.lean#L8-L11

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_bc.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_BasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.BasePf

theorem LateralTheory.E.BasePf.polyPO {A C : CommRingCat.{0}} (f : A ⟶ C) :
    IsPushout (pC A) f (CommRingCat.ofHom (Polynomial.mapRingHom f.hom)) (pC C) := by sorry
