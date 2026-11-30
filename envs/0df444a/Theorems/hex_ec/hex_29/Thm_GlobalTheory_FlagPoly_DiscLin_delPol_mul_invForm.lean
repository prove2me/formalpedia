-- Prove2me | Theorems.hex_ec.hex_29.Thm_GlobalTheory_FlagPoly_DiscLin_delPol_mul_invForm
-- name    : GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:12.068851+00:00
-- url     : https://prove2.me/theorems/ec296cdd-2bef-59f8-b363-8c38a41664f4
-- title:
--   Disc Lin: del Pol mul inv Form
-- statement:
--   The Disc Lin construction uses the del Pol mul inv Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntisymmetricDiscriminantInvariant.lean#L98-L103

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (al be : ι → ℝ) :
    AntiL j (delPol ι N * invForm j al be) ∧
      (delPol ι N * invForm (N := N) j al be).IsHomogeneous (dimFl ι N + 1) := by sorry
