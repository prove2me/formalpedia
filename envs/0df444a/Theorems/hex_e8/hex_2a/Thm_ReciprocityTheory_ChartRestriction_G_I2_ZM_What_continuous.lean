-- Prove2me | Theorems.hex_e8.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_What_continuous
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.What_continuous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:32:43.58872+00:00
-- url     : https://prove2.me/theorems/e82a3abd-7c0f-56c6-99d8-d0c77ba1e7f9
-- title:
--   ZM: What continuous
-- statement:
--   The ZM construction uses the What continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/WhatContinuous.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/WhatContinuous.lean#L22-L26

import Definitions.hex_2a.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeSplit
import Definitions.hex_42.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_WhatContinuous
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.What_continuous (hI : IsSplit P I) (hP : Ext.PackingCount) :
    Continuous fun p : (Fin (Module.finrank ℝ (IR I)) → ℝ) × (Fin (2 * Fintype.card (Fin (gB (IR I)))) → ℝ) =>
      What hI hP p.1 p.2 := by sorry
