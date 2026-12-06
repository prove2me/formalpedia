-- Prove2me | Theorems.hex_fd.hex_9b.Thm_P2M_PositivityTheory_LocInh_filq___eq_1828a7942459
-- name    : P2M_PositivityTheory_LocInh_filq___eq_1828a7942459
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:56.2285+00:00
-- url     : https://prove2.me/theorems/fd9b4482-0484-510d-bd58-b1b712882c12
-- title:
--   P2 M Positivity Theory Loc Inh filq   eq 1828a7942459: P2 M Positivity Theory Loc Inh filq   eq 1828a7942459
-- statement:
--   The P2 M Positivity Theory Loc Inh filq   eq 1828a7942459 construction uses the P2 M Positivity Theory Loc Inh filq   eq 1828a7942459 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L89-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L89-L102

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_PositivityTheory_LocInh_filq___eq_1828a7942459 (T : LocTied6 l P AI) (J : ThetaL P AI) {x : P.R.BdR} {y : Per6.BdRp l}
    (h : T.eD x = algebraMap (Per6.BdRp l) (Per6.BdR l) y) {z : Om l}
    (hz : Per6.θD l y = (z : ℂ_[l])) : J.θ x = (z : ℂ_[l]) := by sorry

alias «PositivityTheory».«LocInh».«filq_θ_eq» := P2M_PositivityTheory_LocInh_filq___eq_1828a7942459
