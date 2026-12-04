-- Prove2me | Theorems.hex_e5.hex_39.Thm_CrystallineSemistableComparison_PAlg_IsTest_idem
-- name    : CrystallineSemistableComparison.PAlg.IsTest.idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:39:18.639993+00:00
-- url     : https://prove2.me/theorems/e5392fd3-b59e-555c-803a-398dbddf4af7
-- title:
--   Is Test: idem
-- statement:
--   The Is Test construction uses the idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L78-L84

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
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
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}

theorem CrystallineSemistableComparison.PAlg.IsTest.idem (h : A.IsTest) (e : A.Ug) (he : IsIdempotentElem e) :
    ∃! e₀ : A.A, IsIdempotentElem e₀ ∧ algebraMap A.U A.Ug (A.sharp e₀) = e := by sorry
