-- Prove2me | Theorems.hex_f6.hex_ca.Thm_GlobalTheory_Eis_Conv_red_gl
-- name    : GlobalTheory.Eis.Conv.red_gl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:55.149015+00:00
-- url     : https://prove2.me/theorems/f6ca3246-ea19-53d5-95fb-2be1b0ff4f98
-- title:
--   Conv: red gl
-- statement:
--   The Conv construction uses the red gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DetGramSmul.lean#L172-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DetGramSmul.lean#L172-L223

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLinearIndependentOfRatIndependent
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_40.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdeleCoverModFieldShrunkCompactStatement
import Definitions.hex_ca.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCoverStatement
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZeroStatement
import Definitions.hex_16.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinityStatement
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRpowOfFibreCardLeStatement
import Definitions.hex_3f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntGeneratorsCardEqOfIsLatticePiStatement
import Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentVecMulOfSpanRatStatement
import Definitions.hex_4a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramDetIndexSublatticeStatement
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixInvEntriesBoundedStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslateStatement
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmAdeleSplitComplexFiniteAdelesStatement
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TotallyComplexSpanEmbeddingsAndFinrankStatement
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Module

theorem GlobalTheory.Eis.Conv.red_gl (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hc : IsCMExt F E σ) (n : ℕ) : ∃ Ω : Set (AF F ⊗[F] E), IsCompact Ω ∧ ∀ β : GL (Fin n) (AF F ⊗[F] E),
      ∃ (δ : GL (Fin n) E) (l : Fin n → ℤ) (c : GL (Fin n) (AF F ⊗[F] E)), (∀ i j, c.1 i j ∈ Ω ∧ c⁻¹.1 i j ∈ Ω) ∧
        δ.1.map (inclR (F := F) (AF F)) * β.1 = diagonal (fun i => (halfE F E ^ l i).1) * c.1 := by sorry
