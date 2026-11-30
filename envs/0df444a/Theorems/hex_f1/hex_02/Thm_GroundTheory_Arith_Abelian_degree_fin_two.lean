-- Prove2me | Theorems.hex_f1.hex_02.Thm_GroundTheory_Arith_Abelian_degree_fin_two
-- name    : GroundTheory.Arith.Abelian.degree_fin_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:08.305697+00:00
-- url     : https://prove2.me/theorems/f102f2c9-8350-59a1-ad78-ff62c25d8def
-- title:
--   Abelian: degree fin two
-- statement:
--   The Abelian construction uses the degree fin two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L305-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L305-L306

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}

theorem GroundTheory.Arith.Abelian.degree_fin_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by sorry
