-- Prove2me | Theorems.hex_e9.hex_82.Thm_GlobalTheory_WittBound_sig_bound
-- name    : GlobalTheory.WittBound.sig_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:41.284793+00:00
-- url     : https://prove2.me/theorems/e9825510-15ad-53e1-82c2-556c6c8d7b61
-- title:
--   Witt Bound: sig bound
-- statement:
--   The Witt Bound construction uses the sig bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L70-L86

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittBound
open Matrix

theorem GlobalTheory.WittBound.sig_bound {n r p q : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : HasSig M p q) (V : Matrix (Fin n) (Fin r) ℂ)
    (hV : V.transpose * M * V.map star = 0) (hinj : ∀ x, V *ᵥ x = 0 → x = 0) : r ≤ p ∧ r ≤ q := by sorry
