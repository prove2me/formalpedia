-- Prove2me | Theorems.hex_fd.hex_0f.Thm_GlobalTheory_ProductChart_exists_inj_near_one
-- name    : GlobalTheory.ProductChart.exists_inj_near_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:18:58.878977+00:00
-- url     : https://prove2.me/theorems/fd0fe40c-9bcd-56b1-b00d-b9b75e1e6f9d
-- title:
--   Product Chart: exists inj near one
-- statement:
--   The Product Chart construction uses the exists inj near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L259-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyBallSubset.lean#L259-L322

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem GlobalTheory.ProductChart.exists_inj_near_one {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ i, inG ε (E i))
    (hE : ∀ i j, ip (E i) (E j) = if i = j then 1 else 0) :
    ∃ ρ > 0, ∀ g h : Matrix (Fin n) (Fin n) ℂ, inUJ ε g → inUJ ε h → ‖g - 1‖ ≤ ρ → ‖h - 1‖ ≤ ρ →
      coords E g = coords E h → g = h := by sorry
