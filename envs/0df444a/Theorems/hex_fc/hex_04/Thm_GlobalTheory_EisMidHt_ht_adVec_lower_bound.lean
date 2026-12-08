-- Prove2me | Theorems.hex_fc.hex_04.Thm_GlobalTheory_EisMidHt_ht_adVec_lower_bound
-- name    : GlobalTheory.EisMidHt.ht_adVec_lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:41.047619+00:00
-- url     : https://prove2.me/theorems/fc047238-077c-5a0c-9fdd-def56edf2dfc
-- title:
--   Eis Mid Ht: ht ad Vec lower bound
-- statement:
--   The Eis Mid Ht construction uses the ht ad Vec lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L160-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L160-L200

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.EisMidHt.LowBd

theorem GlobalTheory.EisMidHt.ht_adVec_lower_bound : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), IsCMExt F E σ → Submodule.IsLattice E L →
      ∃ δ : ℝ, 0 < δ ∧ (∀ y : Fin n → E, y ≠ 0 → δ ≤ GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F y)) ∧
        ∀ y : Fin n → E, y ≠ 0 → ∀ w : InfinitePlace F,
          0 < GlobalTheory.EisMidHt.normInf a w (fun i => compInf F E w (GlobalTheory.EisMidHt.adVec F y i)) := by sorry
