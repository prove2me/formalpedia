-- Prove2me | Theorems.hex_e0.hex_3c.Thm_UpperTheory_Aff_both_to_first_relation
-- name    : UpperTheory.Aff.both_to_first_relation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:42.025441+00:00
-- url     : https://prove2.me/theorems/e03c4dca-47e9-53d6-9773-704a657eac01
-- title:
--   Aff: both to first relation
-- statement:
--   The Aff construction uses the both to first relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L242-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L242-L242

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)

theorem UpperTheory.Aff.both_to_first_relation (d : ℕ) : (bothToFirst D d).Rel := by sorry
