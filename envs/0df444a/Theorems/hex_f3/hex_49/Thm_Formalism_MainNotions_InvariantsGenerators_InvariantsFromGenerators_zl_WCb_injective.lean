-- Prove2me | Theorems.hex_f3.hex_49.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_zl_WCb_injective
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.zl_WCb_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:46:59.778884+00:00
-- url     : https://prove2.me/theorems/f34985be-6466-5aee-b5f5-c0479f7ae055
-- title:
--   Invariants From Generators: zl WCb injective
-- statement:
--   The Invariants From Generators construction uses the zl WCb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ZlWCbInjective.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ZlWCbInjective.lean#L12-L17

import Mathlib
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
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
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.zl_WCb_injective : Function.Injective (algebraMap ℤ_[l] (WCb l)) := by sorry
