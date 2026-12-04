-- Prove2me | Theorems.hex_de.hex_5a.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_rawBT_indexed_cons
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_indexed_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:12.526839+00:00
-- url     : https://prove2.me/theorems/de5a2ecd-8ec7-52a9-b87c-a0a741525dd1
-- title:
--   Word Ind Pf: raw BT indexed cons
-- statement:
--   The Word Ind Pf construction uses the raw BT indexed cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L221-L227

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Theorems.hex_d8.hex_63.Thm_CCRuleCW_LieW_tail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_indexed_cons (κ : ℂ) (l : C.Letter) (w : List C.Letter) (x : Wd.Ix (Fin (w.length + 1)) → ℂ → E)
    (e : Wd.Ix (Fin (w.length + 1))) :
    rawBT κ (D.positionted (l :: w)) x e =
      row κ l.1 (l.2 : ℂ) (rawBT κ (D.positionted w) (fun b => x (Fin.cons 0 b : Wd.Ix (Fin (w.length + 1)))) (Fin.tail e))
        (rawBT κ (D.positionted w) (fun b => x (Fin.cons 1 b : Wd.Ix (Fin (w.length + 1)))) (Fin.tail e)) (e 0) := by sorry
