-- Prove2me | Theorems.hex_dc.hex_f2.Thm_Formalism_MainNotions_LiftingTheory_lkd_den
-- name    : Formalism.MainNotions.LiftingTheory.lkd_den
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:18:46.275316+00:00
-- url     : https://prove2.me/theorems/dcf2474c-40e4-5c9f-8409-85230a045831
-- title:
--   Lifting Theory: lkd den
-- statement:
--   The Lifting Theory construction uses the lkd den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L47-L67

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.LiftingTheory.lkd_den (P : LocPrime l) (LL : FinExt l) (c : ↥LL.1) :
    ∃ a : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 a ≠ 0 ∧
      ∃ o : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 a * c = algebraMap ↥(OL LL) ↥LL.1 o := by sorry
