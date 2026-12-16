-- Prove2me | Theorems.hex_df.hex_59.Thm_GlobalTheory_T_padicPoints_similitude_GL_product_bijective
-- name    : GlobalTheory.T.padicPoints_similitude_GL_product_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:04:21.040163+00:00
-- url     : https://prove2.me/theorems/df594fe2-ba02-5825-bf8d-0407f3ad9e82
-- title:
--   T: padic Points similitude GL product bijective
-- statement:
--   The T construction uses the padic Points similitude GL product bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicPointsSimilitudeGLProductBijectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ba.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijective
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_c8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicPoints_similitude_GL_product_bijective : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), Function.Bijective G.localization₂ := by sorry
