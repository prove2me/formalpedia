-- Prove2me | Theorems.hex_f6.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_ioExp
-- name    : Formalism.MainNotions.ColumnSystems.Pf.expFact_ioExp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:30:02.610198+00:00
-- url     : https://prove2.me/theorems/f694cc3a-49ce-5a85-b538-cdd6ac3226bd
-- title:
--   Pf: exp Fact io Exp
-- statement:
--   The Pf construction uses the exp Fact io Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ExpFactIoExp.lean#L62-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ExpFactIoExp.lean#L62-L101

import Definitions.hex_d0.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactAbs
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
import Definitions.hex_f1.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ExpFactIoExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.expFact_ioExp (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (μ : BV C0 CE1 CE2 X j →₀ ℕ) :
    expFact (ioExp C0 CE1 CE2 X j b μ) = Rblk C0 CE1 CE2 X j b *
      ∏ v : BV C0 CE1 CE2 X j, (baseExp C0 CE1 CE2 X j b (symVar C0 CE1 CE2 X j v) +
        symLev X.p C0 CE1 CE2 X j v * μ v).factorial := by sorry
