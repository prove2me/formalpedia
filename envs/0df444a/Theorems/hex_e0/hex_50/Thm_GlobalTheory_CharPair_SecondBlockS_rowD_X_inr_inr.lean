-- Prove2me | Theorems.hex_e0.hex_50.Thm_GlobalTheory_CharPair_SecondBlockS_rowD_X_inr_inr
-- name    : GlobalTheory.CharPair.SecondBlockS.rowD_X_inr_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:10.560981+00:00
-- url     : https://prove2.me/theorems/e050fd61-91a7-5e05-8fad-640439a731b5
-- title:
--   Second Block S: row D X inr inr
-- statement:
--   The Second Block S construction uses the row D X inr inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointLowerBlock.lean#L39-L47

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.DefLift.BilFischer
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SecondBlockS
variable {P Q S : ℕ}

theorem GlobalTheory.CharPair.SecondBlockS.rowD_X_inr_inr (b b' i : Fin Q) (c : Fin S) :
    rowD b b' (X (Sum.inr i, Sum.inr c) : Pol P Q 0 S) =
      if i = b then X (Sum.inr b', Sum.inr c) else 0 := by sorry
