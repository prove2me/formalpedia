-- Prove2me | Theorems.hex_fe.hex_2d.Thm_LateralTheory_E_LeafExcPf_LeafMono_pf
-- name    : LateralTheory.E.LeafExcPf.LeafMono_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:08.390136+00:00
-- url     : https://prove2.me/theorems/fe2d3638-00f1-5e99-9802-76460590dbe8
-- title:
--   Leaf Exc Pf: Leaf Mono pf
-- statement:
--   The Leaf Exc Pf construction uses the Leaf Mono pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L24-L38

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafExcPf.LeafMono_pf : LeafMono := by sorry
