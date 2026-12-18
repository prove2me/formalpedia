-- Prove2me | Theorems.hex_eb.hex_6e.Thm_GlobalTheory_LowFilt_equivOfIsometry_apply
-- name    : GlobalTheory.LowFilt.equivOfIsometry_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:14:58.527486+00:00
-- url     : https://prove2.me/theorems/eb6ed767-979e-55cb-9c13-c7c3d8198800
-- title:
--   Low Filt: equiv Of Isometry apply
-- statement:
--   The Low Filt construction uses the equiv Of Isometry apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfIsometryApply.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivOfIsometryApply.lean#L72-L73

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La}
variable (D)

theorem GlobalTheory.LowFilt.equivOfIsometry_apply (g : D.La →ₗ[𝓞 E] D.La) (hg : ∀ a b, D.EF (g a) (g b) = D.EF a b) (a : D.La) :
    equivOfIsometry D g hg a = g a := by sorry

attribute [defeq] GlobalTheory.LowFilt.equivOfIsometry_apply
