-- Prove2me | Theorems.hex_e6.hex_fa.Thm_GlobalTheory_T_isUnit_stalk_transition_pulledBack_flagFrames
-- name    : GlobalTheory.T.isUnit_stalk_transition_pulledBack_flagFrames
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:27:00.726745+00:00
-- url     : https://prove2.me/theorems/e6faed89-05f1-5e0b-b3c0-2ec743345c29
-- title:
--   T: is Unit stalk transition pulled Back flag Frames
-- statement:
--   The T construction uses the is Unit stalk transition pulled Back flag Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitStalkTransitionPulledBackFlagFramesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitStalkTransitionPulledBackFlagFramesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFrames
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_90.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFramesStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_stalk_transition_pulledBack_flagFrames : ∀ (F : Type) [Field F] (X Y : Var F) (ι : Type) [Fintype ι] (m : ι → ℕ) (E : Fr (ratOf X) m 0) (E' : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), Refines E E' φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → ∀ z : W.Z, ∀ A₁ ∈ E'.S (W.p₁ z), ∀ A₂ ∈ E'.S (W.p₂ z), Par 0 (algebraMap (W.Z.presheaf.stalk z) W.Z.functionField).range (A₁.map W.α₁ * (A₂.map W.α₂)⁻¹) := by sorry
