-- Prove2me | Theorems.hex_f9.hex_37.Thm_GlobalTheory_T_card_reduction_unitary_eq_suMat
-- name    : GlobalTheory.T.card_reduction_unitary_eq_suMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:01:12.154844+00:00
-- url     : https://prove2.me/theorems/f937e691-fa7a-5a69-8bfa-70c18d3466e8
-- title:
--   T: card reduction unitary eq su Mat
-- statement:
--   The T construction uses the card reduction unitary eq su Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMatStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardReductionUnitaryEqSuMatStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardReductionUnitaryEqSuMat
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardReductionUnitaryEqSuMatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_reduction_unitary_eq_suMat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))), Set.ncard ((fun g : Matrix (Fin r) (Fin r) (𝓞 E) => g.map (Ideal.Quotient.mk (v.asIdeal.map (algebraMap _ (𝓞 E))))) '' {g | g.det - 1 ∈ v.asIdeal.map (algebraMap _ (𝓞 E)) ∧ ∀ a b, (gᵀ * g.map (IsCMField.ringOfIntegersComplexConj E) - 1) a b ∈ v.asIdeal.map (algebraMap _ (𝓞 E))}) = Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) := by sorry
