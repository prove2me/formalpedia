-- Prove2me | Theorems.hex_f2.hex_9f.Thm_LateralTheory_E_LeafNegPf_cone_isZero
-- name    : LateralTheory.E.LeafNegPf.cone_isZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:51.14159+00:00
-- url     : https://prove2.me/theorems/f29fbeeb-53bc-5dda-af8f-797cfc829d0d
-- title:
--   Leaf Neg Pf: cone is Zero
-- statement:
--   The Leaf Neg Pf construction uses the cone is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNegPf.lean#L21-L26

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNegPf

theorem LateralTheory.E.LeafNegPf.cone_isZero (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E) (p : ℤ) (hp : 0 < p) :
    IsZero ((mappingCone ((chains R).map f)).X p) := by sorry
