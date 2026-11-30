-- Prove2me | Theorems.hex_de.hex_7f.Thm_LateralTheory_E_LocACPf_map_zero_of_mem
-- name    : LateralTheory.E.LocACPf.map_zero_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:44.603735+00:00
-- url     : https://prove2.me/theorems/de7f52c0-577a-5ed8-9c04-f289df9e86e8
-- title:
--   Loc ACPf: map zero of mem
-- statement:
--   The Loc ACPf construction uses the map zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocACPf.lean#L13-L27

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_1c.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_LocACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.LocACPf
variable {W : Type} [CommRing W]

theorem LateralTheory.E.LocACPf.map_zero_of_mem (hW : ProdACF W) (p : Ideal W) [p.IsPrime] {a : W} (ha : a ∈ p) :
    algebraMap W (Localization.AtPrime p) a = 0 := by sorry
