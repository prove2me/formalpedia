-- Prove2me | Theorems.hex_e7.hex_c1.Thm_GlobalTheory_OnMatGram_normSq_basis_le
-- name    : GlobalTheory.OnMatGram.normSq_basis_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:07:37.924389+00:00
-- url     : https://prove2.me/theorems/e7c19bc8-033a-5b47-a0d7-78d8dd47528f
-- title:
--   On Mat Gram: norm Sq basis le
-- statement:
--   The On Mat Gram construction uses the norm Sq basis le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylGramDeterminantLeDimPowDim.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylGramDeterminantLeDimPowDim.lean#L27-L31

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_a7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMinorLeOneAndHadamardColumnsStatement
import Definitions.hex_71.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylGramDeterminantLeDimPowDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.OnMatGram

theorem GlobalTheory.OnMatGram.normSq_basis_le {n : ℕ} (la : Fin n → ℕ) (j : Idx la) :
    normSq la (basis la ℂ j).1 ≤ dim la := by sorry
