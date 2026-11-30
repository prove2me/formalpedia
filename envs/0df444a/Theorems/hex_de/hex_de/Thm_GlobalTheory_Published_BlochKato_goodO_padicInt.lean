-- Prove2me | Theorems.hex_de.hex_de.Thm_GlobalTheory_Published_BlochKato_goodO_padicInt
-- name    : GlobalTheory.Published.BlochKato.goodO_padicInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:12.117915+00:00
-- url     : https://prove2.me/theorems/dedef398-a6f1-4b02-a03c-2dc4ae7de787
-- title:
--   Bloch Kato: good O padic Int
-- statement:
--   The Bloch Kato construction uses the good O padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RationalDualityOfAllCoefficients.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RationalDualityOfAllCoefficients.lean#L99-L101

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Module
open GlobalTheory.Published.BlochKato
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Published.BlochKato.goodO_padicInt : GoodO (Qp := ℚ_[l]) ℚ_[l] ℤ_[l] := by sorry
