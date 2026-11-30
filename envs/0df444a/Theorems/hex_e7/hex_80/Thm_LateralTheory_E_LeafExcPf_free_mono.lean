-- Prove2me | Theorems.hex_e7.hex_80.Thm_LateralTheory_E_LeafExcPf_free_mono
-- name    : LateralTheory.E.LeafExcPf.free_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:57.046589+00:00
-- url     : https://prove2.me/theorems/e780a859-aee8-5d7b-bb5c-7cb811cb9bf2
-- title:
--   Leaf Exc Pf: free mono
-- statement:
--   The Leaf Exc Pf construction uses the free mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ConeExcision/ExcisionOfConePush.lean#L19-L22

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

theorem LateralTheory.E.LeafExcPf.free_mono {X Y : PSh} (g : X ⟶ Y) [Mono g] : Mono ((free R).map g) := by sorry
