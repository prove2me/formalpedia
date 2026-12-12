-- Prove2me | Theorems.hex_f0.hex_43.Thm_GlobalTheory_EisModular_den_ne
-- name    : GlobalTheory.EisModular.den_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:32.461567+00:00
-- url     : https://prove2.me/theorems/f043ebff-2bea-5a10-b995-f3ce562707b6
-- title:
--   Eis Modular: den ne
-- statement:
--   The Eis Modular construction uses the den ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L126-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualIffLatM.lean#L126-L140

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.EisModular.den_ne {a b c d : F} (h : a * d - b * c = 1) {z : Emb F → ℂ} (hz : z ∈ halfSpace F) (τ : Emb F) :
    den c d z τ ≠ 0 := by sorry
