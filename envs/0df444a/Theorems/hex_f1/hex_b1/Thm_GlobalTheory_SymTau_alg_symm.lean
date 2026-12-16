-- Prove2me | Theorems.hex_f1.hex_b1.Thm_GlobalTheory_SymTau_alg_symm
-- name    : GlobalTheory.SymTau.alg_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:21:45.536218+00:00
-- url     : https://prove2.me/theorems/f1b14c4c-8e4e-5874-a4a7-d80a87fa225d
-- title:
--   Sym Tau: alg symm
-- statement:
--   The Sym Tau construction uses the alg symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTrivialisationOfBalancedBimultiplicativ.lean#L184-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTrivialisationOfBalancedBimultiplicativ.lean#L184-L192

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

theorem GlobalTheory.SymTau.alg_symm (Y Z a b a' b' : G) (v₁ v₂ v₃ v₄ u₁ u₁' u₀ : U) (e₁ : v₄ * u₁ = v₁) (e₂ : v₂ * u₁' = v₃)
    (sw : u₁' * u₀ = 1) (sm : u₁ * u₀ = θ a b Y * (θ b' a' Z)⁻¹) :
    v₁ * v₂ * (θ a b Y)⁻¹ = v₃ * v₄ * (θ a' b' Z)⁻¹ := by sorry
