-- Prove2me | Theorems.hex_e4.hex_ca.Thm_PositivityTheory_HtPt_Ch_mem_eig
-- name    : PositivityTheory.HtPt.Ch.mem_eig
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:32.762401+00:00
-- url     : https://prove2.me/theorems/e4ca7b41-0afd-5aca-a5a1-be8bc7ca23bb
-- title:
--   Ch: mem eig
-- statement:
--   The Ch construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChSplit.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChSplit.lean#L9-L12

import Mathlib
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch

theorem PositivityTheory.HtPt.Ch.mem_eig {K O V : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : O → V →ₗ[K] V)
    (χ : O → K) (x : V) : x ∈ eig ρ χ ↔ ∀ a, ρ a x = χ a • x := by sorry
