-- Prove2me | Theorems.hex_f1.hex_c9.Thm_CrystallineSemistableComparison_exists_pd_l
-- name    : CrystallineSemistableComparison.exists_pd_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:07:56.74923+00:00
-- url     : https://prove2.me/theorems/f1c9ec30-7484-5436-b61c-80abbf6b2554
-- title:
--   Crystalline Semistable Comparison: exists pd l
-- statement:
--   The Crystalline Semistable Comparison construction uses the exists pd l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/ExistsDpPow.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/ExistsDpPow.lean#L33-L42

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.exists_pd_l {S : Type} [CommRing S] (l : ℕ) [hl : Fact l.Prime] (hu : ∀ u : ℕ, ¬ l ∣ u → IsUnit (u : S)) (ht : R.TF S)
    (m : ℕ) : ∃ δ : DividedPowers ((Ideal.span {(l : S)}).map (Ideal.Quotient.mk (Ideal.span {(l : S) ^ m}))),
      R.IsPd (Ideal.Quotient.mk _) (Ideal.span {(l : S)}) δ := by sorry
