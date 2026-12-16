-- Prove2me | Theorems.hex_ec.hex_13.Thm_GlobalTheory_SymTau_alg_first
-- name    : GlobalTheory.SymTau.alg_first
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:26:22.036098+00:00
-- url     : https://prove2.me/theorems/ec13e8ae-691a-5a04-9cc2-bccc94834d64
-- title:
--   Sym Tau: alg first
-- statement:
--   The Sym Tau construction uses the alg first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTrivialisationOfBalancedBimultiplicativ.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTrivialisationOfBalancedBimultiplicativ.lean#L144-L154

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTrivialisationOfBalancedBimultiplicativ
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymTau
variable {G U : Type} [CommGroup G] [CommGroup U] {θ : G → G → G → U} (C : IsCub θ)
include C

theorem GlobalTheory.SymTau.alg_first (Y Y' a b : G) (v₁ v₂ x₁ x₂ y₁ y₂ : U) (h₁ : v₁ * θ Y Y' a = x₁ * x₂) (h₂ : v₂ * θ Y Y' b = y₁ * y₂) :
    v₁ * v₂ * (θ a b (Y * Y'))⁻¹ * θ Y Y' (a * b) = x₁ * y₁ * (θ a b Y)⁻¹ * (x₂ * y₂ * (θ a b Y')⁻¹) := by sorry
