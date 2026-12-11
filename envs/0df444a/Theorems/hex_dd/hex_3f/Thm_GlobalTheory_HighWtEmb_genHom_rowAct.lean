-- Prove2me | Theorems.hex_dd.hex_3f.Thm_GlobalTheory_HighWtEmb_genHom_rowAct
-- name    : GlobalTheory.HighWtEmb.genHom_rowAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:25:28.250993+00:00
-- url     : https://prove2.me/theorems/dd3fcd29-7e01-51a5-bbbc-6c4a27e992db
-- title:
--   High Wt Emb: gen Hom row Act
-- statement:
--   The High Wt Emb construction uses the gen Hom row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefHomGenHomMonomial.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefHomGenHomMonomial.lean#L202-L210

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt
open GlobalTheory GlobalTheory.HighWtEmb
variable (O : Type) [CommRing O] (N : ℕ)

theorem GlobalTheory.HighWtEmb.genHom_rowAct (A : Matrix (Fin N) (Fin N) O) (f : MvPolynomial (Fin N × Fin N) O) :
    genHom O N (rowAct O A f) = extHom O N (rowAct O A) (genHom O N f) := by sorry
