-- Prove2me | Theorems.hex_dd.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_Eij_sq
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.Eij_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:57:05.423944+00:00
-- url     : https://prove2.me/theorems/dded473b-f0ec-4fa7-9397-646d243e8372
-- title:
--   MG: Eij sq
-- statement:
--   The MG construction uses the Eij sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L31-L34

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.Eij_sq (i j : Fin r) (hij : i ≠ j) (s : ℂ) : Eij i j s * Eij i j s = 0 := by sorry
