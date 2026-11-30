-- Prove2me | Theorems.hex_f7.hex_f5.Thm_Formalism_MainNotions_DIV_CutDivD_sum_char
-- name    : Formalism.MainNotions.DIV.CutDivD.sum_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:28.31301+00:00
-- url     : https://prove2.me/theorems/f7f54738-8a10-58c9-9d05-b8d3083d7f8c
-- title:
--   Cut Div D: sum char
-- statement:
--   The Cut Div D construction uses the sum char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutDivD.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutDivD.lean#L21-L51

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
import Definitions.hex_34.hex_2b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_LocalAdditiveCharacterExpansion
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutDivD
open Finset
open Finset

theorem Formalism.MainNotions.DIV.CutDivD.sum_char {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime] {ζ : R}
    {ι : Type} [Fintype ι] [DecidableEq ι] (hζ : IsPrimitiveRoot ζ p) (w : ι → ZMod p) :
    ∑ y : ι → ZMod p, ζ ^ (∑ a, w a * y a).val =
      if w = 0 then (p : R) ^ Fintype.card ι else 0 := by sorry
