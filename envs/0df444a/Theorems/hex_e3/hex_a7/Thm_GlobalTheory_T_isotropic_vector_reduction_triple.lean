-- Prove2me | Theorems.hex_e3.hex_a7.Thm_GlobalTheory_T_isotropic_vector_reduction_triple
-- name    : GlobalTheory.T.isotropic_vector_reduction_triple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:04:23.074704+00:00
-- url     : https://prove2.me/theorems/e3a7392f-e5e4-57a1-bfa0-3478bcac05f1
-- title:
--   T: isotropic vector reduction triple
-- statement:
--   The T construction uses the isotropic vector reduction triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorReductionTripleStatement.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorReductionTripleStatement.lean#L19-L23

import Mathlib
import Definitions.hex_c0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTriple
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_75.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTripleStatement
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotropic_vector_reduction_triple : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G₁ : Geo σ a b) X om₁ om₁', IsTriple B G₁ X om₁ om₁' →
    (∃ z : Fin (a + b) → E, z ≠ 0 ∧ form σ G₁.W.J z z = 0) →
    ∃ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' ∧
      ∃ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ := by sorry
