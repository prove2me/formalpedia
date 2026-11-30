-- Prove2me | Theorems.hex_ec.hex_6c.Thm_GlobalTheory_TrivLevel_trivAt_level
-- name    : GlobalTheory.TrivLevel.trivAt_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:10:57.377867+00:00
-- url     : https://prove2.me/theorems/ec6ccda0-c252-5234-89bc-bd3f33b495a9
-- title:
--   Triv Level: triv At level
-- statement:
--   The Triv Level construction uses the triv At level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/LevelDvdBadN.lean#L39-L41

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_98.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelDvdBadN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrivLevel

theorem GlobalTheory.TrivLevel.trivAt_level : ∀ (D : D7) (T : Full D), LawsFull T → (0 < badN D ↔ 0 ∉ D.host.levelPrimes) ∧ ∀ j, InR D j → ∀ (n m : ℕ) (Λ : GenLat D.host.E m), Λ.TrivAt (badN D) → Λ.TrivAt (T.dδ j n).l₂.M := by sorry
