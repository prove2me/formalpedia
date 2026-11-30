-- Prove2me | Theorems.hex_e2.hex_64.Thm_LateralTheory_E_LeafTruncPf_heart_zero
-- name    : LateralTheory.E.LeafTruncPf.heart_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:32.581045+00:00
-- url     : https://prove2.me/theorems/e2647793-14af-598e-a653-393104076a76
-- title:
--   Leaf Trunc Pf: heart zero
-- statement:
--   The Leaf Trunc Pf construction uses the heart zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean#L39-L51

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
open LateralTheory LateralTheory.E LateralTheory.E.LeafTruncPf
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem LateralTheory.E.LeafTruncPf.heart_zero {X Y : DerivedCategory C} (n : ℤ) [X.IsGE n] [X.IsLE n] [Y.IsGE n] [Y.IsLE n]
    (χ : X ⟶ Y) (hχ : (DerivedCategory.homologyFunctor C n).map χ = 0) : χ = 0 := by sorry
