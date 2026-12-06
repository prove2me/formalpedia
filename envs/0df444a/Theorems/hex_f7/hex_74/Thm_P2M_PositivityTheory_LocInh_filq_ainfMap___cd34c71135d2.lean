-- Prove2me | Theorems.hex_f7.hex_74.Thm_P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2
-- name    : P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:38.413706+00:00
-- url     : https://prove2.me/theorems/f7747e1b-253b-5198-b05e-de875e496554
-- title:
--   P2 M Positivity Theory Loc Inh filq ainf Map   cd34c71135d2: P2 M Positivity Theory Loc Inh filq ainf Map   cd34c71135d2
-- statement:
--   The P2 M Positivity Theory Loc Inh filq ainf Map   cd34c71135d2 construction uses the P2 M Positivity Theory Loc Inh filq ainf Map   cd34c71135d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L39-L43

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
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

theorem P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2 (AI : LocAinf l P) :
    Per6.ainfMap l AI.ξ = AInf.xi (K := ℂ_[l]) (Per6.tiltMap l AI.ε) := by sorry

alias «PositivityTheory».«LocInh».«filq_ainfMap_ξ» := P2M_PositivityTheory_LocInh_filq_ainfMap___cd34c71135d2
