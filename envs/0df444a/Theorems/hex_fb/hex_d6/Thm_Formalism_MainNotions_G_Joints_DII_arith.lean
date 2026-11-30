-- Prove2me | Theorems.hex_fb.hex_d6.Thm_Formalism_MainNotions_G_Joints_DII_arith
-- name    : Formalism.MainNotions.G.Joints.DII_arith
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:39:48.174652+00:00
-- url     : https://prove2.me/theorems/fbd6170b-9817-5971-aff8-d2c6da29b75d
-- title:
--   Joints: DII arith
-- statement:
--   The Joints construction uses the DII arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L13-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L13-L54

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.DII_arith (x DII Np N1 r k lb n' c c0 b' : ℝ) (hx : 500 ≤ x) (hDII0 : 0 ≤ DII) (hNp0 : 0 ≤ Np) (hN10 : 0 ≤ N1)
    (hr0 : 0 ≤ r) (hk0 : 0 ≤ k) (hlb0 : 0 ≤ lb) (hn0 : 0 ≤ n') (hc0 : 0 ≤ c) (hc00 : 0 ≤ c0)
    (hDII : 480 * DII ≤ x) (hNp : Np ≤ 40 * x ^ 3) (hN1 : N1 ≤ x) (hr : r ≤ x) (hk : k ≤ x ^ 6) (hlb : lb ≤ 4 * x)
    (hn : n' ≤ x ^ 3) (hc : c ≤ b') (hc0' : c0 ≤ 5 * b') (hb : 1 ≤ b') :
    DII * Np * (N1 ^ 3 + r ^ 5 + k ^ 2) * lb + 2 * r * n' * c + r * Np * c0 + 1 ≤ x ^ 18 * b' := by sorry
