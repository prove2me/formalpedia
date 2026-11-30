-- Prove2me | Theorems.hex_fa.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_star_real_smul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2.star_real_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:17:21.157005+00:00
-- url     : https://prove2.me/theorems/fa7f957e-8298-41c9-9034-214d87cf76e1
-- title:
--   Pin2: star real smul
-- statement:
--   The Pin2 construction uses the star real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L12-L14

import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2.star_real_smul {g : ℕ} (t : ℝ) (v : Fin g → ℂ) : star ((t : ℂ) • v) = (t : ℂ) • star v := by sorry
