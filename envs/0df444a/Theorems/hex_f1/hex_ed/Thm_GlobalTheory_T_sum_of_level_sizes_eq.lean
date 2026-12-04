-- Prove2me | Theorems.hex_f1.hex_ed.Thm_GlobalTheory_T_sum_of_level_sizes_eq
-- name    : GlobalTheory.T.sum_of_level_sizes_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:28.854392+00:00
-- url     : https://prove2.me/theorems/f1ed1d4b-d588-540b-8db2-ad3abdfdebd6
-- title:
--   T: sum of level sizes eq
-- statement:
--   The T construction uses the sum of level sizes eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SumOfLevelSizesEqStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SumOfLevelSizesEqStatement.lean#L12-L13

import Mathlib
import Definitions.hex_9e.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEq
import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_of_level_sizes_eq : ∀ (n M : ℕ) (lev : Fin n → ℕ), (∀ a, lev a < M) → ∑ i, sz lev M i = n := by sorry
