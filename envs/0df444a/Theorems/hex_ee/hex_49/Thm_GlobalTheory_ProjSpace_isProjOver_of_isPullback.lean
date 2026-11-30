-- Prove2me | Theorems.hex_ee.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback
-- name    : GlobalTheory.ProjSpace.isProjOver_of_isPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:00.252714+00:00
-- url     : https://prove2.me/theorems/ee491b96-c5d1-432a-827e-0bd6a236858a
-- title:
--   Proj Space: is Proj Over of is Pullback
-- statement:
--   The Proj Space construction uses the is Proj Over of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverOfIsPullback.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverOfIsPullback.lean#L14-L18

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory GlobalTheory.ProjSpace

theorem GlobalTheory.ProjSpace.isProjOver_of_isPullback {R : Type} [CommRing R] {X Y Z : Scheme.{0}} {p : Z ⟶ X} {q : Z ⟶ Y}
    {f : X ⟶ Sp R} {g : Y ⟶ Sp R} (sq : IsPullback p q f g) (hf : IsProjOver f) (hg : IsProjOver g) :
    IsProjOver (p ≫ f) := by sorry
