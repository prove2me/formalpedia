-- Prove2me | Theorems.hex_ec.hex_06.Thm_P2M_PositivityTheory_LocInh__Q_cyc_76b21b627eb2
-- name    : P2M_PositivityTheory_LocInh__Q_cyc_76b21b627eb2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:17.444529+00:00
-- url     : https://prove2.me/theorems/ec062d8d-7e7c-5e2c-ac6b-616ea92ca4f8
-- title:
--   P2 M Positivity Theory Loc Inh  Q cyc 76b21b627eb2: P2 M Positivity Theory Loc Inh  Q cyc 76b21b627eb2
-- statement:
--   The P2 M Positivity Theory Loc Inh  Q cyc 76b21b627eb2 construction uses the P2 M Positivity Theory Loc Inh  Q cyc 76b21b627eb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L119-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/PhiGalCris.lean#L119-L131

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh__Q_cyc_76b21b627eb2 (g : GQ l) (m : ℕ) (ζ : Om l) (hζ : ζ ^ (l ^ m) = 1) :
    ∃ a : ℕ, ‖(χQ l g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a := by sorry

alias «PositivityTheory».«LocInh».«χQ_cyc» := P2M_PositivityTheory_LocInh__Q_cyc_76b21b627eb2
