-- Prove2me | Theorems.hex_e3.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_det_unip
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.det_unip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:57:13.117635+00:00
-- url     : https://prove2.me/theorems/e314a935-de94-4315-9a8b-de9bb1608337
-- title:
--   MG: det unip
-- statement:
--   The MG construction uses the det unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L39-L51

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.det_unip (i j : Fin r) (hji : j < i) (s : ℂ) : (1 + Eij i j s).det = 1 := by sorry
