-- Prove2me | Theorems.hex_fd.hex_14.Thm_GlobalTheory_Published_NefRiemannRoch_nefBigIff
-- name    : GlobalTheory.Published.NefRiemannRoch.nefBigIff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:24:36.167423+00:00
-- url     : https://prove2.me/theorems/fd14a00c-2551-58fa-b636-d01217e77326
-- title:
--   Nef Riemann Roch: nef Big Iff
-- statement:
--   The Nef Riemann Roch construction uses the nef Big Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsAlgClosedBaseChange.lean#L165-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsAlgClosedBaseChange.lean#L165-L166

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.NefRiemannRoch.nefBigIff (h : NefRiemannRoch) : NefBigIff := by sorry
