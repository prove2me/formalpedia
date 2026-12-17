-- Prove2me | Theorems.hex_fd.hex_5d.Thm_GlobalTheory_UPel_HT_forget_map_finite_etale_surjective
-- name    : GlobalTheory.UPel.HT.forget_map_finite_etale_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:19:23.145302+00:00
-- url     : https://prove2.me/theorems/fd5dd3d5-c21d-5803-b507-e8467b02c0c4
-- title:
--   HT: forget map finite etale surjective
-- statement:
--   The HT construction uses the forget map finite etale surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLevelForgettingFiniteEtaleSurjective.lean#L19-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLevelForgettingFiniteEtaleSurjective.lean#L19-L101

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_5d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleLevelLiftScheme
import Definitions.hex_f5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleLevelLiftSchemeStatement
import Definitions.hex_4e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIsLevelLiftOfPointStatement
import Definitions.hex_20.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylorStatement
import Definitions.hex_4c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHigherLevelPointsEqOfSameImageStatement
import Definitions.hex_9c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudeIffOfSpecializesGeometricPointsStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_55.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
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
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.UPel.HT.forget_map_finite_etale_surjective : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N N' : ℕ) (hd : N ∣ N') (hc : N'.Coprime p), 3 ≤ N → ∀ (M : Model b N) (M' : Model b N') (t : M'.X ⟶ M.X), t ≫ M.s = M'.s → Nonempty (ObjMap (M'.univ.forget N hd hc) M.univ t) → IsFinite t ∧ Etale t ∧ Surjective t := by sorry
