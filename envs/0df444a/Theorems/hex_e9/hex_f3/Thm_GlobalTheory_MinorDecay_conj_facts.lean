-- Prove2me | Theorems.hex_e9.hex_f3.Thm_GlobalTheory_MinorDecay_conj_facts
-- name    : GlobalTheory.MinorDecay.conj_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:26.262466+00:00
-- url     : https://prove2.me/theorems/e9f3fded-9905-4459-b2bf-816de01f2a63
-- title:
--   Minor Decay: conj facts
-- statement:
--   The Minor Decay construction uses the conj facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L47-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L47-L79

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CumulantLowerBoundOfBoundedCentredStatement
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorExpHermitianEqConvexExpSumStatement
import Definitions.hex_07.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivLeadMinorExpHermitianZeroDiagStatement
import Definitions.hex_66.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLeStatement
import Definitions.hex_90.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGapStatement
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.MinorDecay

theorem GlobalTheory.MinorDecay.conj_facts {n : ℕ} {ε : Fin n → Bool} {X k : Matrix (Fin n) (Fin n) ℂ} (h : inP ε X)
    (hk : k ∈ Kset ε) :
    inP ε (k⁻¹ * X * k) ∧ hs (k⁻¹ * X * k) = hs X ∧
      k⁻¹ * NormedSpace.exp X * k = NormedSpace.exp (k⁻¹ * X * k) := by sorry
