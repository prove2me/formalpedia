-- Prove2me | Theorems.hex_f9.hex_72.Thm_GlobalTheory_HodgeDegPos_degFl_hodge_pow
-- name    : GlobalTheory.HodgeDegPos.degFl_hodge_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:19.026802+00:00
-- url     : https://prove2.me/theorems/f9729081-eb42-524e-99e7-49d53e79c439
-- title:
--   Hodge Deg Pos: deg Fl hodge pow
-- statement:
--   The Hodge Deg Pos construction uses the deg Fl hodge pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L304-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApolMonomialLeft.lean#L304-L335

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.HodgeDegPos.degFl_hodge_pow (j : ℕ) (hj : j ≤ N) :
    facM (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))) * degFl ι N (lamA ι N j ^ dimGr ι N j * fibPt ι N j) =
      ((dimGr ι N j).factorial : ℝ) * 2 ^ dimGr ι N j * facM (Finsupp.equivFunOnFinite.symm (fibExp ι N j)) := by sorry
