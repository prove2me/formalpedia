-- Prove2me | Theorems.hex_f1.hex_29.Thm_GlobalTheory_UTau0_SecondDiff_prod_symmetricPullback_formalSum_eq
-- name    : GlobalTheory.UTau0.SecondDiff.prod_symmetricPullback_formalSum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:20:13.028042+00:00
-- url     : https://prove2.me/theorems/f129ddf1-992d-537c-bfa4-c3a9115e9da1
-- title:
--   Second Diff: prod symmetric Pullback formal Sum eq
-- statement:
--   The Second Diff construction uses the prod symmetric Pullback formal Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPullbackGeneratorSecondDifference.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPullbackGeneratorSecondDifference.lean#L13-L29

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_f7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPullbackGeneratorSecondDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UTau0 GlobalTheory.UTau0.SecondDiff

theorem GlobalTheory.UTau0.SecondDiff.prod_symmetricPullback_formalSum_eq {R : Type} [CommRing R] [IsDomain R] (D₀ : DegPre R) (f : D₀.P.A ⟶ D₀.P.A) {T : Over (Sp R)}
    (q : T ⟶ D₀.P.A) {U : Type} [CommGroup U] (h : (T.left ⟶ D₀.P.A.left) → U) :
    ∏ i, h (q.left ≫ GlobalTheory.UTau0.w0φ D₀ f i) ^ GlobalTheory.UTau0.w0ε i =
      h (q * (q ≫ f)).left * (h q.left ^ 2)⁻¹ * (h (q ≫ f).left)⁻¹ * h (1 : T ⟶ D₀.P.A).left ^ 2 := by sorry
