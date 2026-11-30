-- Prove2me | Theorems.hex_f1.hex_29.Thm_Formalism_MainNotions_KTwoCosetCount_final_arith
-- name    : Formalism.MainNotions.KTwoCosetCount.final_arith
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:04:51.231728+00:00
-- url     : https://prove2.me/theorems/f1297bf0-4f5a-5f21-a824-270055da97bd
-- title:
--   KTwo Coset Count: final arith
-- statement:
--   The KTwo Coset Count construction uses the final arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L59-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L59-L122

import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
import Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.KTwoCosetCount.final_arith {L Cl CH rd : ℝ} {r m f n j : ℕ} (hL : 1 < L) (hCl : 0 < Cl) (hrd1 : 1 ≤ rd)
    (hrdL : Real.log rd ≤ L / Cl) (hr : 1 ≤ r) (hrm : r ≤ m) (hjr : j ≤ r) (hnf : n ≤ f) (hf : 1 ≤ f) :
    (2 : ℝ) ^ j * ((64 * (rd ^ (((2 * (r * r) : ℕ)) : ℝ) * (max 1 (2 * Real.exp L ^ (CH * (m : ℝ)))) ^ (2 * r))) ^ (2 * n)) ^ j ≤
      (Real.exp L ^ (ccOf CH Cl * (m : ℝ) ^ 2 * f)) ^ (ccOf CH Cl * (r : ℝ)) := by sorry
