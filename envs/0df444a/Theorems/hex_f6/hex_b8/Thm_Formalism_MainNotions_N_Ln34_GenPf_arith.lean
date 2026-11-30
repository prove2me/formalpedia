-- Prove2me | Theorems.hex_f6.hex_b8.Thm_Formalism_MainNotions_N_Ln34_GenPf_arith
-- name    : Formalism.MainNotions.N.Ln34.GenPf.arith
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:29:54.921256+00:00
-- url     : https://prove2.me/theorems/f6b88f4f-91e5-544e-af92-ea48140675a0
-- title:
--   Gen Pf: arith
-- statement:
--   The Gen Pf construction uses the arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GeneratorBoundOfHypotheses.lean#L217-L223

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.GenPf.arith {tc sc N r H0 : ℕ} {S : ℤ} (hts : tc ≤ sc) (hs : (sc : ℤ) ≤ H0 + r + S)
    (h0 : H0 ≤ r) (hS : S ≤ (N : ℤ) * r) : tc ≤ 2 * ((N + 1) * r) := by sorry
