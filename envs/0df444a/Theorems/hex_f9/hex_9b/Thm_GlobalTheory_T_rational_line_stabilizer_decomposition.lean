-- Prove2me | Theorems.hex_f9.hex_9b.Thm_GlobalTheory_T_rational_line_stabilizer_decomposition
-- name    : GlobalTheory.T.rational_line_stabilizer_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:28:01.508483+00:00
-- url     : https://prove2.me/theorems/f99b30fe-7198-50b0-9282-2722726bd506
-- title:
--   T: rational line stabilizer decomposition
-- statement:
--   The T construction uses the rational line stabilizer decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLineStabilizerDecompositionStatement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLineStabilizerDecompositionStatement.lean#L16-L19

import Mathlib
import Definitions.hex_03.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLineStabilizerDecomposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLineStabilizerDecompositionStatement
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
open GlobalTheory.ConeSmallUnf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_line_stabilizer_decomposition : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) {n d₁ : ℕ} (W : Spc F E n) (W₁ : Spc F E d₁) (H' : Plane E n d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ p ∈ ratU σ W.J, ∀ t : (AE F E)ˣ, mat p *ᵥ incV F H'.x = t.1 • incV F H'.x →
    ∃ u ∈ unip σ W H', ∃ h₁ ∈ ratU σ W₁.J, ∃ m : UA σ W.J, IsLevi (W₁ := W₁) H' t h₁ m ∧ p = u * m := by sorry
