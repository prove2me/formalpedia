-- Prove2me | Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_HsPsProof_hsPs
-- name    : GlobalTheory.CompanionTheory.HsPsProof.hsPs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:26.6009+00:00
-- url     : https://prove2.me/theorems/f4564e9e-16c8-5afd-a1c3-7a6d4f22c3e1
-- title:
--   Hs Ps Proof: hs Ps
-- statement:
--   The Hs Ps Proof construction uses the hs Ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HsOpIntegralRankOne.lean#L134-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HsOpIntegralRankOne.lean#L134-L154

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_8d.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_DecPos
import Definitions.hex_84.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiFacts
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
import Definitions.hex_51.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HsOpIntegralRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HsPsProof
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.HsPsProof.hsPs : HsPs := by sorry
