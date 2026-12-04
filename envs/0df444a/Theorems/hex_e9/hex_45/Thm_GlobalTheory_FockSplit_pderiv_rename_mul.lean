-- Prove2me | Theorems.hex_e9.hex_45.Thm_GlobalTheory_FockSplit_pderiv_rename_mul
-- name    : GlobalTheory.FockSplit.pderiv_rename_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:06:53.522566+00:00
-- url     : https://prove2.me/theorems/e9450bd7-6fe4-5117-a91b-94e19c15ba6a
-- title:
--   Fock Split: pderiv rename mul
-- statement:
--   The Fock Split construction uses the pderiv rename mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonzeroEquivariantPairingHasForm.lean#L56-L58

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.FockSplit
variable {P Q R S : ℕ}
variable {R' S' : ℕ} (j : Ln P Q R' S' → Ln P Q R S)

theorem GlobalTheory.FockSplit.pderiv_rename_mul (hj : Function.Injective j) (k : Ln P Q R' S') (f : Pol P Q R' S') (G : Pol P Q R S)
    (hG : pderiv (j k) G = 0) : pderiv (j k) (rename j f * G) = rename j (pderiv k f) * G := by sorry
