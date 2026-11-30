-- Prove2me | Theorems.hex_f3.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNefGeneric_isProjVarF_map_81763e434928
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNefGeneric_isProjVarF_map_81763e434928
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:40.683776+00:00
-- url     : https://prove2.me/theorems/f30e1c1c-40bc-5d65-bc8a-6f8569f14b8b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nef Generic is Proj Var F map 81763e434928: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nef Generic is Proj Var F map 8176
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nef Generic is Proj Var F map 81763e434928 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nef Generic is Proj Var F map 81763e434928 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNefGeneric.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNefGeneric.lean#L33-L61

import Mathlib
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_20.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedProductNonneg
import Definitions.hex_e6.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNefGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNefGeneric_isProjVarF_map_81763e434928 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {W : Ideal (MRing ι)} {d : ℕ} (hW : IsArithVar W (d + 1)) :
    IsProjVarF (W.map (MvPolynomial.map (Int.castRingHom ℚ))) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNefGeneric».«isProjVarF_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNefGeneric_isProjVarF_map_81763e434928
