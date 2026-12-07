-- Prove2me | Theorems.hex_e8.hex_99.Thm_GlobalTheory_T_compact_weil_l2_invariant
-- name    : GlobalTheory.T.compact_weil_l2_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:29.119829+00:00
-- url     : https://prove2.me/theorems/e8990117-94ca-5849-b252-693c44b208ca
-- title:
--   T: compact weil l2 invariant
-- statement:
--   The T construction uses the compact weil l2 invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactWeilL2InvariantStatement.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactWeilL2InvariantStatement.lean#L14-L18

import Mathlib
import Definitions.hex_95.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeilL2Invariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_86.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationL2Isometry
import Definitions.hex_26.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactWeilL2InvariantStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compact_weil_l2_invariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (om : Rep σ X W) (χ₁ χ₂ : Chr F E),
    B.IsGood σ → M.IsGood B.ψ → M.IsWeil B.ψ χ₁ χ₂ om → ∀ k ∈ KInf σ W B.emb, ∀ f f₁ : SInf F (Fin n × Fin d),
      Acts (evI F) (om (1, k)) (⇑f) (⇑f₁) → ∫⁻ x, ‖f₁ x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by sorry
