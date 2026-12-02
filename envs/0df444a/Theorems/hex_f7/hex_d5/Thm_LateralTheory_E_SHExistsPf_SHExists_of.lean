-- Prove2me | Theorems.hex_f7.hex_d5.Thm_LateralTheory_E_SHExistsPf_SHExists_of
-- name    : LateralTheory.E.SHExistsPf.SHExists_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:41:08.26916+00:00
-- url     : https://prove2.me/theorems/f7d5e90d-1359-5458-971a-03fb5340a816
-- title:
--   SHExists Pf: SHExists of
-- statement:
--   The SHExists Pf construction uses the SHExists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHExistsPf.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHExistsPf.lean#L16-L33

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.SHExistsPf

theorem LateralTheory.E.SHExistsPf.SHExists_of (hL : SHLoc) (hA : LocAt) (hC : Comp) : t_E3Cut.SHExists := by sorry
