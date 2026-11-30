-- Prove2me | Theorems.hex_ee.hex_49.Thm_P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8
-- name    : P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:47:48.222498+00:00
-- url     : https://prove2.me/theorems/ee49e3b2-4b03-55d8-ba71-52afb63bd13e
-- title:
--   P2 M Ground Theory Arith Abelian stage Y dvd   056233582ea8: P2 M Ground Theory Arith Abelian stage Y dvd   056233582ea8
-- statement:
--   The P2 M Ground Theory Arith Abelian stage Y dvd   056233582ea8 construction uses the P2 M Ground Theory Arith Abelian stage Y dvd   056233582ea8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L144-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L144-L160

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8 {i : ℕ} (hS : StageY π (i + 2) W) : π ^ (2 * i + 7) ∣ W.Δ := by sorry

alias «GroundTheory».«Arith».«Abelian».«stageY_dvd_Δ» := P2M_GroundTheory_Arith_Abelian_stageY_dvd___056233582ea8
