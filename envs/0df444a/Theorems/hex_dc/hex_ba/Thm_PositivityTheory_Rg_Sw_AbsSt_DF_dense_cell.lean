-- Prove2me | Theorems.hex_dc.hex_ba.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dense_cell
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.dense_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:26:51.649073+00:00
-- url     : https://prove2.me/theorems/dcbaad21-bae3-5027-9b4e-c19a8e9ead9e
-- title:
--   DF: dense cell
-- statement:
--   The DF construction uses the dense cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DenseCell.lean#L117-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DenseCell.lean#L117-L132

import Mathlib
import Definitions.hex_7c.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
import Definitions.hex_c1.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DenseCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology Polynomial
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.DF.dense_cell : Dense {y : GR n | (mR y).toBlocks₂₁.det ≠ 0} := by sorry
