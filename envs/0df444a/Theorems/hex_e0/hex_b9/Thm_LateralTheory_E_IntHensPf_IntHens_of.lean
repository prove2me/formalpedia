-- Prove2me | Theorems.hex_e0.hex_b9.Thm_LateralTheory_E_IntHensPf_IntHens_of
-- name    : LateralTheory.E.IntHensPf.IntHens_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:54.765355+00:00
-- url     : https://prove2.me/theorems/e0b9cea9-7583-4c3f-8362-23a29981afa4
-- title:
--   Int Hens Pf: Int Hens of
-- statement:
--   The Int Hens Pf construction uses the Int Hens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L79-L83

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_08.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_IntHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.IntHensPf

theorem LateralTheory.E.IntHensPf.IntHens_of : LateralTheory.E.IntPBPf.IntHens := by sorry
