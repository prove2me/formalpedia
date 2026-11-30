-- Prove2me | Theorems.hex_ff.hex_cc.Thm_GlobalTheory_LeviConstTerm_nilM_conjN
-- name    : GlobalTheory.LeviConstTerm.nilM_conjN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:01.88024+00:00
-- url     : https://prove2.me/theorems/ffccdd15-3962-450e-8da2-4505838f28ca
-- title:
--   Levi Const Term: nil M conj N
-- statement:
--   The Levi Const Term construction uses the nil M conj N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L53-L66

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}

theorem GlobalTheory.LeviConstTerm.nilM_conjN {m n : Matrix (Fin a) (Fin a) R} (hm : IsBlockSL2Embedding r m) (hn : IsBlockSL2Embedding r n) (x : BlockIx a r → R) :
    nilM (conjN m n x) = m * nilM x * n := by sorry
