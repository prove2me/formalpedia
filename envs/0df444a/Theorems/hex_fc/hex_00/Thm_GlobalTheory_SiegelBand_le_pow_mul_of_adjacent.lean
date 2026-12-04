-- Prove2me | Theorems.hex_fc.hex_00.Thm_GlobalTheory_SiegelBand_le_pow_mul_of_adjacent
-- name    : GlobalTheory.SiegelBand.le_pow_mul_of_adjacent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:45.14594+00:00
-- url     : https://prove2.me/theorems/fc00683f-51b6-56f8-9b9a-3c45414b71dd
-- title:
--   Siegel Band: le pow mul of adjacent
-- statement:
--   The Siegel Band construction uses the le pow mul of adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompactDetBandSiegelSet.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompactDetBandSiegelSet.lean#L14-L43

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
open scoped Pointwise
open GlobalTheory GlobalTheory.SiegelBand
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.IdeleGroup

theorem GlobalTheory.SiegelBand.le_pow_mul_of_adjacent {a : ℕ} (ρ : Fin a → ℝ) (hρ : ∀ i, 0 < ρ i) {Q : ℝ} (hQ : 1 ≤ Q)
    (hadj : ∀ i j : Fin a, (j : ℕ) = i + 1 → ρ i ≤ Q * ρ j ∧ ρ j ≤ Q * ρ i) (i j : Fin a) :
    ρ i ≤ Q ^ a * ρ j := by sorry
