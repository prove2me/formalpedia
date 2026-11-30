-- Prove2me | Theorems.hex_f4.hex_06.Thm_GlobalTheory_KumIdeal_exists_mul_modEq_ppow
-- name    : GlobalTheory.KumIdeal.exists_mul_modEq_ppow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:12:41.772949+00:00
-- url     : https://prove2.me/theorems/f40602f7-abe3-5630-a1db-9326af1e25db
-- title:
--   Kum Ideal: exists mul mod Eq ppow
-- statement:
--   The Kum Ideal construction uses the exists mul mod Eq ppow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZetaSubOneMemSpanGaloisDifferences.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ZetaSubOneMemSpanGaloisDifferences.lean#L13-L26

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralTraceEqZetaSubOneTopStatement
import Definitions.hex_ff.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubPrimeDivZetaSubOneMulIsUnitStatement
import Definitions.hex_ad.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.KumIdeal

theorem GlobalTheory.KumIdeal.exists_mul_modEq_ppow {p : ℕ} (hp : p.Prime) {n a : ℕ} (hn : 1 ≤ n) (ha : ¬ p ^ n ∣ a) :
    ∃ k, k * a ≡ p ^ (n - 1) [MOD p ^ n] := by sorry
