-- Prove2me | Theorems.hex_e3.hex_c8.Thm_LateralTheory_E_E4_GeomPf_desc_split
-- name    : LateralTheory.E.E4.GeomPf.desc_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:03.784888+00:00
-- url     : https://prove2.me/theorems/e3c8ad44-56bd-51d1-a241-8e4780dbb94e
-- title:
--   Geom Pf: desc split
-- statement:
--   The Geom Pf construction uses the desc split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L19-L35

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.GeomPf

theorem LateralTheory.E.E4.GeomPf.desc_split {n : ℕ} (Z : Fin (n + 1) → Scheme.{0}) {X : Scheme.{0}} (ι : ∀ j, Z j ⟶ X) :
    Sigma.desc ι = (splitIso Z).hom ≫ coprod.desc (ι 0) (Sigma.desc fun i => ι i.succ) := by sorry
