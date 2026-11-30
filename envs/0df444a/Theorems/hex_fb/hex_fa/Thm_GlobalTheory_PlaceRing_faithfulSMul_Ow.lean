-- Prove2me | Theorems.hex_fb.hex_fa.Thm_GlobalTheory_PlaceRing_faithfulSMul_Ow
-- name    : GlobalTheory.PlaceRing.faithfulSMul_Ow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:13.708805+00:00
-- url     : https://prove2.me/theorems/fbfad3c6-efea-4523-a9a4-9bb32d552cd5
-- title:
--   Place Ring: faithful SMul Ow
-- statement:
--   The Place Ring construction uses the faithful SMul Ow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMaximalIdealIffNormLt.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMaximalIdealIffNormLt.lean#L37-L50

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceRing
open IsDedekindDomain NumberField ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.EigenLieCompare

theorem GlobalTheory.PlaceRing.faithfulSMul_Ow (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    {w : HeightOneSpectrum (𝓞 E)} [Algebra ℤ_[p] (Ow w)] : FaithfulSMul ℤ_[p] (Ow w) := by sorry
