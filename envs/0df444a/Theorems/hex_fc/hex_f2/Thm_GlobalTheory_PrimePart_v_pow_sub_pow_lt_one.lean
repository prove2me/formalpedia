-- Prove2me | Theorems.hex_fc.hex_f2.Thm_GlobalTheory_PrimePart_v_pow_sub_pow_lt_one
-- name    : GlobalTheory.PrimePart.v_pow_sub_pow_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:34.347764+00:00
-- url     : https://prove2.me/theorems/fcf2edd5-2cad-56cc-9753-2341cdb3a541
-- title:
--   Prime Part: v pow sub pow lt one
-- statement:
--   The Prime Part construction uses the v pow sub pow lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegersApproximatingRootOfUnityTwists.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegersApproximatingRootOfUnityTwists.lean#L15-L26

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_86.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCard
import Definitions.hex_f5.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationPowPrimePowSubGeStatement
import Definitions.hex_52.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegersApproximatingRootOfUnityTwists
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
open GlobalTheory GlobalTheory.PrimePart
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth
  GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes

theorem GlobalTheory.PrimePart.v_pow_sub_pow_lt_one {C : Type} [Field C] (v : Valuation C NNReal) {x y : C} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by sorry
