-- Prove2me | Theorems.hex_e5.hex_da.Thm_PositivityTheory_LocInh_filq_aD_mem_iff
-- name    : PositivityTheory.LocInh.filq_aD_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:48.583859+00:00
-- url     : https://prove2.me/theorems/e5da9f3c-8e6e-5b3e-9b79-73399ed3047f
-- title:
--   Loc Inh: filq a D mem iff
-- statement:
--   The Loc Inh construction uses the filq a D mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/FilQuot.lean#L45-L61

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

theorem PositivityTheory.LocInh.filq_aD_mem_iff (AI : LocAinf l P) (a : Ainf l) (n : ℕ) :
    Per6.aD l a ∈ RingHom.ker (Per6.θD l) ^ n ↔ AI.ξ ^ n ∣ a := by sorry
