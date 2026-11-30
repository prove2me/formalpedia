-- Prove2me | Theorems.hex_f7.hex_54.Thm_GroundTheory_Arith_Abelian_card_quadRoots
-- name    : GroundTheory.Arith.Abelian.card_quadRoots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:18.976163+00:00
-- url     : https://prove2.me/theorems/f7546def-92ce-560f-891a-e101199ec143
-- title:
--   Abelian: card quad Roots
-- statement:
--   The Abelian construction uses the card quad Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L17-L21

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]

theorem GroundTheory.Arith.Abelian.card_quadRoots {a b c : k} (ha : a ≠ 0) : (quadRoots a b c).card ≤ 2 := by sorry
