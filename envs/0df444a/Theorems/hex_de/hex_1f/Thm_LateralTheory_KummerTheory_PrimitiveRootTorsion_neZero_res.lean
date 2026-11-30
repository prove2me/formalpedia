-- Prove2me | Theorems.hex_de.hex_1f.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_neZero_res
-- name    : LateralTheory.KummerTheory.PrimitiveRootTorsion.neZero_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:56.199366+00:00
-- url     : https://prove2.me/theorems/de1fa3d7-816b-5be9-b41d-854a8aafc685
-- title:
--   Primitive Root Torsion: ne Zero res
-- statement:
--   The Primitive Root Torsion construction uses the ne Zero res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L23-L24

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
variable {q : ℕ} [NeZero q] {B : Type} [CommRing B] [IsLocalRing B]

theorem LateralTheory.KummerTheory.PrimitiveRootTorsion.neZero_res (hq : IsUnit (q : B)) : NeZero (q : ResidueField B) := by sorry
