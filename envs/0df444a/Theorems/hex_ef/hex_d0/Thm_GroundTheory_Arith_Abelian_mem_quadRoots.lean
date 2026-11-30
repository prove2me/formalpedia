-- Prove2me | Theorems.hex_ef.hex_d0.Thm_GroundTheory_Arith_Abelian_mem_quadRoots
-- name    : GroundTheory.Arith.Abelian.mem_quadRoots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:18.968348+00:00
-- url     : https://prove2.me/theorems/efd0fa67-1329-5f41-893d-8b8953bc7c5a
-- title:
--   Abelian: mem quad Roots
-- statement:
--   The Abelian construction uses the mem quad Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L23-L30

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

theorem GroundTheory.Arith.Abelian.mem_quadRoots {a b c t : k} (ha : a ≠ 0) (h : a * t ^ 2 + b * t + c = 0) :
    t ∈ quadRoots a b c := by sorry
