-- Prove2me | Theorems.hex_ed.hex_f0.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_coe
-- name    : Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:20.222611+00:00
-- url     : https://prove2.me/theorems/edf0ed75-ce05-5bea-94a1-d8a83bc7544e
-- title:
--   Frobenius Span Lemma: phib coe
-- statement:
--   The Frobenius Span Lemma construction uses the phib coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PhibOLComplete.lean#L15-L19

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_43.hex_17.Thm_Formalism_MainNotions_LiftingTheory_phib_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phib_coe (p : ℕ) :
    ((phibY O p : Polynomial O) : PowerSeries O) = (1 + PowerSeries.X) ^ p - 1 := by sorry
