-- Prove2me | Theorems.hex_dd.hex_c7.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_principalisation_closed
-- name    : PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:30:48.470575+00:00
-- url     : https://prove2.me/theorems/ddc79021-6f2a-58a1-b3aa-ded02bbbd29d
-- title:
--   Weights Compact Stabilizer: principalisation closed
-- statement:
--   The Weights Compact Stabilizer construction uses the principalisation closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/PrincipalisationClosed.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/PrincipalisationClosed.lean#L14-L38

import Mathlib
import Definitions.hex_28.hex_0b.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroOfBoundary
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PrincipalisationOfCharZero
import Definitions.hex_75.hex_95.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup GlobalTheory.CompanionTheory.Hypotheses₂.ResKSide GlobalTheory.CompanionTheory.Hypotheses₂.CentreOver

theorem PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisation_closed : GlobalTheory.Published.Principalisation := by sorry
