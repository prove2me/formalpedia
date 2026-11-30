-- Prove2me | Theorems.hex_e5.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_AnFrameC_adj_symm
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC.adj_symm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:04:53.591728+00:00
-- url     : https://prove2.me/theorems/e57fd59e-626f-5ee7-925c-255247e10b26
-- title:
--   An Frame C: adj symm
-- statement:
--   The An Frame C construction uses the adj symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/AnFrameC.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/AnFrameC.lean#L84-L87

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_e3.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
variable {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.AnFrameC.adj_symm (hH : Hm.IsHermitian) (A Ab : (Fin g → ℂ) → (Fin g → ℂ))
    (hA : ∀ z w, hermForm Hm (A z) w = hermForm Hm z (Ab w)) (z w : Fin g → ℂ) :
    hermForm Hm (Ab z) w = hermForm Hm z (A w) := by sorry
