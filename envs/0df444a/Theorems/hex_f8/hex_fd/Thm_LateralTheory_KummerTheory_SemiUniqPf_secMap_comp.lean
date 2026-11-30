-- Prove2me | Theorems.hex_f8.hex_fd.Thm_LateralTheory_KummerTheory_SemiUniqPf_secMap_comp
-- name    : LateralTheory.KummerTheory.SemiUniqPf.secMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:23.637784+00:00
-- url     : https://prove2.me/theorems/f8fd1a02-b979-5e79-abf4-412b93fb5245
-- title:
--   Semi Uniq Pf: sec Map comp
-- statement:
--   The Semi Uniq Pf construction uses the sec Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SemiUniqPf.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SemiUniqPf.lean#L18-L19

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_63.hex_b9.Def_Development_EtaleCohomology_KummerTheory_SemiUniqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SemiUniqPf

theorem LateralTheory.KummerTheory.SemiUniqPf.secMap_comp {R : Type} [CommRing R] {F G M : Shv R} (f : F ⟶ G) (g : G ⟶ M) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map (f ≫ g) a = Sec.map g (Sec.map f a) := by sorry
