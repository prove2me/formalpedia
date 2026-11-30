-- Prove2me | Theorems.hex_f4.hex_81.Thm_Formalism_MainNotions_WachCoordinates_Br_unram_of_caseA
-- name    : Formalism.MainNotions.WachCoordinates.Br.unram_of_caseA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:43.830961+00:00
-- url     : https://prove2.me/theorems/f481a612-66e4-55e7-9347-b712f0b3b613
-- title:
--   Br: unram of case A
-- statement:
--   The Br construction uses the unram of case A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalTheoremOfUnramifiedLifting.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalTheoremOfUnramifiedLifting.lean#L43-L47

import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_d2.hex_ce.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtBc
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfUnramifiedLifting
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.WachCoordinates.Br.unram_of_caseA {K LL : FinExt l} (hA : CaseA K LL) :
    Function.Bijective (algebraMap ↥(K0 K) ↥K.1) := by sorry
