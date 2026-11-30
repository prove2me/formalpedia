-- Prove2me | Theorems.hex_e2.hex_2c.Thm_GlobalTheory_TorsionIntegral_multiples
-- name    : GlobalTheory.TorsionIntegral.multiples
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:15:10.005511+00:00
-- url     : https://prove2.me/theorems/e22c0a5a-6e0d-58a9-9a4f-74d553cda0eb
-- title:
--   Torsion Integral: multiples
-- statement:
--   The Torsion Integral construction uses the multiples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L179-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPTorsionIntegralAndDistinctMod.lean#L179-L218

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.TorsionIntegral
open IsLocalRing

theorem GlobalTheory.TorsionIntegral.multiples (L : PeriodPair) (W : ValuationSubring ℂ) (h2 : (2 : ℂ)⁻¹ ∈ W)
    (hg2 : L.g₂ ∈ W) (hg3 : L.g₃ ∈ W) {t : ℂ} (ht : t ∉ L.lattice) (s : W)
    (hs : L.weierstrassP t * s = 1) (hs0 : residue W s = 0) (k : ℕ) :
    (∃ a : W, residue W a = (k : ResidueField W) ^ 2 ∧ IsRecip L (k * t) (a * s)) ∧
    (∃ a : W, residue W a = ((k + 1 : ℕ) : ResidueField W) ^ 2 ∧
      IsRecip L ((k + 1 : ℕ) * t) (a * s)) := by sorry
