-- Prove2me | Theorems.hex_e0.hex_1e.Thm_CompanionTheory_Groth_AltC_nodup_wN
-- name    : CompanionTheory.Groth.AltC.nodup_wN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:35.743356+00:00
-- url     : https://prove2.me/theorems/e01e4745-38c5-5561-8c6a-758b1104dcb6
-- title:
--   Alt C: nodup w N
-- statement:
--   The Alt C construction uses the nodup w N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/AltComb.lean#L105-L112

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_c6.hex_f3.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_AltComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Zc.Cos
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.AltC

theorem CompanionTheory.Groth.AltC.nodup_wN (L : ℕ) (T : Finset ℕ) : (wN L T).Nodup := by sorry
