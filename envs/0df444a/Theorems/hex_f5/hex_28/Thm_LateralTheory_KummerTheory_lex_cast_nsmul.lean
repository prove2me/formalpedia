-- Prove2me | Theorems.hex_f5.hex_28.Thm_LateralTheory_KummerTheory_lex_cast_nsmul
-- name    : LateralTheory.KummerTheory.lex_cast_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:31:39.513138+00:00
-- url     : https://prove2.me/theorems/f5282b42-59af-5270-a53c-43febb88d198
-- title:
--   Kummer Theory: lex cast nsmul
-- statement:
--   The Kummer Theory construction uses the lex cast nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimExtHlPf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/LimExtHlPf.lean#L16-L18

import Definitions.hex_24.hex_9a.Def_Development_EtaleCohomology_KummerTheory_LimitPf
import Definitions.hex_0e.hex_10.Def_Development_EtaleCohomology_KummerTheory_LimExtHlPf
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
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.lex_cast_nsmul {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (m : ℕ) (x : Ht q E n i) :
    Ht.cast hn hi (m • x) = m • Ht.cast hn hi x := by sorry
