-- Prove2me | Theorems.hex_e5.hex_65.Thm_P2M_GlobalTheory_ThKCptBoundX_summable_of_denom_decay__4eb95f1d3afe
-- name    : P2M_GlobalTheory_ThKCptBoundX_summable_of_denom_decay__4eb95f1d3afe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:59.5753+00:00
-- url     : https://prove2.me/theorems/e56510e9-b485-52d4-bc41-65f44759f75a
-- title:
--   P2 M Global Theory Th KCpt Bound X summable of denom decay  4eb95f1d3afe: P2 M Global Theory Th KCpt Bound X summable of denom decay  4eb95f1d3afe
-- statement:
--   The P2 M Global Theory Th KCpt Bound X summable of denom decay  4eb95f1d3afe construction uses the P2 M Global Theory Th KCpt Bound X summable of denom decay  4eb95f1d3afe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentTenth.lean#L334-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentTenth.lean#L334-L384

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapIntertwines
import Definitions.hex_45.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximation
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLattice
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSig
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_dc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThKCptBoundX

theorem P2M_GlobalTheory_ThKCptBoundX_summable_of_denom_decay__4eb95f1d3afe (E : Type) [Field E] [NumberField E] (n : ℕ) :
    ∃ K : ℕ, ∀ (N : ℕ) (h : (Fin n → E) → ℂ), 1 ≤ N → (∀ ξ, h ξ ≠ 0 → ∀ i, ∃ o : 𝓞 E, (N : E) * ξ i = o) →
      ∀ C : ℝ, (∀ ξ, ‖h ξ‖ * (1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i)) ^ K ≤ C) → Summable h := by sorry

alias «GlobalTheory».«ThKCptBoundX».«summable_of_denom_decay'» := P2M_GlobalTheory_ThKCptBoundX_summable_of_denom_decay__4eb95f1d3afe
