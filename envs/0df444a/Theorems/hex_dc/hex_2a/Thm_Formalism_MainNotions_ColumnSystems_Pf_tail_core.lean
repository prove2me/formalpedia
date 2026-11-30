-- Prove2me | Theorems.hex_dc.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_core
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tail_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:09.824508+00:00
-- url     : https://prove2.me/theorems/dc2a2206-7770-50af-8044-441565b0b8f2
-- title:
--   Pf: tail core
-- statement:
--   The Pf construction uses the tail core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L97-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L97-L136

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.tail_core (hCD : ChainDimAt) (hNB : NumBranchAt) (p : ℕ) (La : ℝ) {s : ℕ} (r : ℕ) [NeZero r] (A : ℕ)
    (Ai Ci : Fin s → ℕ) (Np W e : ℝ) (hW : 0 ≤ W)
    (hN : ((pairSet r A Ai Ci).ncard : ℝ) ≤ Np)
    (hwt : ∀ (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ),
      IsPair A Ai Ci mu lam → ¬ KeptPair p La Ai Ci mu lam →
      ((wdim lam : ℚ) : ℝ) ≤ W * (dimMM (r + 1) (A : ℤ) Ai Ci : ℝ))
    (he : Np * W ≤ e) :
    (1 - e) * (dimMM (r + 1) (A : ℤ) Ai Ci : ℝ) ≤ ((keptPairSum p La (r := r) A Ai Ci : ℚ) : ℝ) := by sorry
