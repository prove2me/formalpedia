-- Prove2me | Theorems.hex_e6.hex_e5.Thm_GlobalTheory_DeRham_pullPart_apply
-- name    : GlobalTheory.DeRham.pullPart_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:01.273798+00:00
-- url     : https://prove2.me/theorems/e6e573f2-366d-5408-a8c0-f43761e93a92
-- title:
--   De Rham: pull Part apply
-- statement:
--   The De Rham construction uses the pull Part apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimPullTensorPull.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimPullTensorPull.lean#L158-L161

import Mathlib
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChainComp
import Definitions.hex_cc.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimPullTensorPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped NumberField TensorProduct
open GlobalTheory.Cris DividedPowers
attribute [local instance] Over.cartesianMonoidalCategory
universe u
open GlobalTheory GlobalTheory.DeRham
variable {C : Type} [CommRing C] {O : Type} [Ring O]
  {B B' B'' : Over (Sp C)} [GrpObj B] [GrpObj B'] [GrpObj B'']
variable [IsCommMonObj B] [IsCommMonObj B'] [IsCommMonObj B'']

theorem GlobalTheory.DeRham.pullPart_apply {ρ : RingAct B O} {ρ' : RingAct B' O} {K : Type} [CommRing K] [Algebra K O]
    (χ : K →+* C) (ε : C ⊗[ℤ] O) (u : B' ⟶ B) (hu : GlobalTheory.IwLevel.IsLin ρ' ρ u) (h : epsPart ρ χ ε) :
    haveI := hu.hom
    (pullPart χ ε u hu h : primDR B') = primPull (dp0 C) (𝟙 _) u h := by sorry
