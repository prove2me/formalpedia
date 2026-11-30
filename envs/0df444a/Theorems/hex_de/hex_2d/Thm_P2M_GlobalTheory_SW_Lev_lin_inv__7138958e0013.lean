-- Prove2me | Theorems.hex_de.hex_2d.Thm_P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013
-- name    : P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:20:31.348491+00:00
-- url     : https://prove2.me/theorems/de2dc375-4bc4-586f-93ba-8f3f4b518195
-- title:
--   P2 M Global Theory SW Lev lin inv  7138958e0013: P2 M Global Theory SW Lev lin inv  7138958e0013
-- statement:
--   The P2 M Global Theory SW Lev lin inv  7138958e0013 construction uses the P2 M Global Theory SW Lev lin inv  7138958e0013 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L256-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L256-L257

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}

theorem P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013 (γ : GL (Fin r) E) (v : Fin r → E) : lin γ (lin γ⁻¹ v) = v := by sorry

alias «GlobalTheory».«SW».«Lev».«lin_inv'» := P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013
