-- Prove2me | Theorems.hex_fc.hex_1a.Thm_GlobalTheory_FormalOrigin_Extend_list_foldr_iterate_single_of_nodup
-- name    : GlobalTheory.FormalOrigin.Extend.list_foldr_iterate_single_of_nodup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:12:08.047268+00:00
-- url     : https://prove2.me/theorems/fc1ab234-2218-54da-ae3d-583f1b62cc51
-- title:
--   Extend: list foldr iterate single of nodup
-- statement:
--   The Extend construction uses the list foldr iterate single of nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeries.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSingleDerivationTaylorPowerSeries.lean#L8-L21

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_97.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSingleDerivationTaylorPowerSeries
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend

theorem GlobalTheory.FormalOrigin.Extend.list_foldr_iterate_single_of_nodup {A : Type} {n : ℕ} (d : Fin n → A → A) (j : Fin n) (f : A) :
    ∀ l : List (Fin n), l.Nodup →
      l.foldr (fun i g => (d i)^[(Finsupp.single j 1 : Fin n →₀ ℕ) i] g) f = if j ∈ l then d j f else f := by sorry
