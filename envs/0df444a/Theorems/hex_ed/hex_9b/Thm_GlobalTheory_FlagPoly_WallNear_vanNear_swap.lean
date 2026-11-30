-- Prove2me | Theorems.hex_ed.hex_9b.Thm_GlobalTheory_FlagPoly_WallNear_vanNear_swap
-- name    : GlobalTheory.FlagPoly.WallNear.vanNear_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:38.623888+00:00
-- url     : https://prove2.me/theorems/ed9be90e-21b2-4040-88dc-e3234b838cc2
-- title:
--   Wall Near: van Near swap
-- statement:
--   The Wall Near construction uses the van Near swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L67-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOnWallsNearDiscriminant.lean#L67-L88

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.WallNear.vanNear_swap {P : Pol ι N} {τ : ι} {a b : Fin N} (c d : Fin N)
    (hP : rename (swapAt τ c d) P = -P) (h : VanNear P τ a b) :
    VanNear P τ (Equiv.swap c d a) (Equiv.swap c d b) := by sorry
