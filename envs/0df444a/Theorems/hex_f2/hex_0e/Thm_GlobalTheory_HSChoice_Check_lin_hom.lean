-- Prove2me | Theorems.hex_f2.hex_0e.Thm_GlobalTheory_HSChoice_Check_lin_hom
-- name    : GlobalTheory.HSChoice.Check.lin_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:52:21.772163+00:00
-- url     : https://prove2.me/theorems/f20e0a5a-dc00-5b34-9a82-b7736098686f
-- title:
--   Check: lin hom
-- statement:
--   The Check construction uses the lin hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/JoinCastSucc.lean#L176-L177

import Mathlib
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice
open GlobalTheory.HSChoice.Check

theorem GlobalTheory.HSChoice.Check.lin_hom {K : Type} [Field K] {N : ℕ} (y : Fin N → K) : (lin y).IsHomogeneous 1 := by sorry
