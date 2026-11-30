-- Prove2me | Theorems.hex_eb.hex_2d.Thm_GlobalTheory_UPel_HT_Datum_finrank_La_ringOfIntegers
-- name    : GlobalTheory.UPel.HT.Datum.finrank_La_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:05:27.322424+00:00
-- url     : https://prove2.me/theorems/eb2d3d5b-0fa4-5319-ac18-5d8d7c053320
-- title:
--   Datum: finrank La ring Of Integers
-- statement:
--   The Datum construction uses the finrank La ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLaRingOfIntegers.lean#L11-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLaRingOfIntegers.lean#L11-L74

import Mathlib
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.Datum.finrank_La_ringOfIntegers :
    ∀ {p : ℕ} [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p),
      letI : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O);
      Module.finrank (𝓞 D.F) D.La = D.m * D.n := by sorry
