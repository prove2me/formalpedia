-- Prove2me | Theorems.hex_fa.hex_a4.Thm_GlobalTheory_SiegelGap_chain_le
-- name    : GlobalTheory.SiegelGap.chain_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:00.038655+00:00
-- url     : https://prove2.me/theorems/faa48ae1-2163-5e7b-8a99-b40a673ed88b
-- title:
--   Siegel Gap: chain le
-- statement:
--   The Siegel Gap construction uses the chain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelDomainLowerBlockEqZeroOfLargeGap.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelDomainLowerBlockEqZeroOfLargeGap.lean#L18-L23

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_50.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelChain
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelDomainLowerBlockEqZeroOfLargeGap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SiegelGap

theorem GlobalTheory.SiegelGap.chain_le {n : ℕ} {d : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ} (hS : GlobalTheory.RedTh.IsSiegel d u)
    (i j : Fin n) (h : i ≤ j) : d i ≤ 4 ^ n * d j := by sorry
