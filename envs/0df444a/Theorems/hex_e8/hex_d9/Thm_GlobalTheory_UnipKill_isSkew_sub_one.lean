-- Prove2me | Theorems.hex_e8.hex_d9.Thm_GlobalTheory_UnipKill_isSkew_sub_one
-- name    : GlobalTheory.UnipKill.isSkew_sub_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:54:00.906474+00:00
-- url     : https://prove2.me/theorems/e8d9a6b8-69fb-5547-a82d-bcb32938cb7c
-- title:
--   Unip Kill: is Skew sub one
-- statement:
--   The Unip Kill construction uses the is Skew sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L123-L132

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (G : Matrix (Fin N) (Fin N) E)

theorem GlobalTheory.UnipKill.isSkew_sub_one {A : Matrix (Fin N) (Fin N) E} (hA : IsIsom G A) (h2 : (A - 1) * (A - 1) = 0) :
    IsSkew G (A - 1) := by sorry
