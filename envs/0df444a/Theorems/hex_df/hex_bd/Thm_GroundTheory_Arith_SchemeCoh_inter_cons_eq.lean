-- Prove2me | Theorems.hex_df.hex_bd.Thm_GroundTheory_Arith_SchemeCoh_inter_cons_eq
-- name    : GroundTheory.Arith.SchemeCoh.inter_cons_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:28:25.797736+00:00
-- url     : https://prove2.me/theorems/dfbd21ed-938b-4694-a73b-b1636418291e
-- title:
--   Scheme Coh: inter cons eq
-- statement:
--   The Scheme Coh construction uses the inter cons eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/LocalizingCech.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/LocalizingCech.lean#L108-L111

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_cd.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Cartan
import Definitions.hex_a9.hex_7d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_LocalizingCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Opposite TopologicalSpace
universe u
variable {X : TopCat.{u}} {P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {R : Type u} [CommRing R]
variable {D : R → Opens X} (A : LocalizingAction P D)
variable {ι : Type u} (U : ι → Opens X)
variable (h : ι → R)
include A

theorem GroundTheory.Arith.SchemeCoh.inter_cons_eq {m : ℕ} (j : ι) (I : Fin (m + 1) → ι) :
    inter (D ∘ h) (Fin.cons j I : Fin (m + 2) → ι) = D ((∏ a, h (I a)) * h j) := by sorry
