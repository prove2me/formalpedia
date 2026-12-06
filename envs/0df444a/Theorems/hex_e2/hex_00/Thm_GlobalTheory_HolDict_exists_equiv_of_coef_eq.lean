-- Prove2me | Theorems.hex_e2.hex_00.Thm_GlobalTheory_HolDict_exists_equiv_of_coef_eq
-- name    : GlobalTheory.HolDict.exists_equiv_of_coef_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:14:56.402824+00:00
-- url     : https://prove2.me/theorems/e200dfad-3697-5f30-ae0d-3ab883e01d6c
-- title:
--   Hol Dict: exists equiv of coef eq
-- statement:
--   The Hol Dict construction uses the exists equiv of coef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L187-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDiscreteSeriesModelsUnitarilyEquivale.lean#L187-L239

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_de.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricIntertwinerOfMatrixCoeffEq
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorMatrixCoeffHolomorphicTypeStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOneStatement
import Definitions.hex_28.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDiscreteSeriesModelsUnitarilyEquivale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict

theorem GlobalTheory.HolDict.exists_equiv_of_coef_eq {n : ℕ} {Hm : Mt n} (hH : Hm.det ≠ 0) {H H' : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {σ : Mt n → (H →L[ℂ] H)} {σ' : Mt n → (H' →L[ℂ] H')} (h : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ)
    (h' : IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ') (hi : IsIrredOn (Formalism.QuantumDeterminants.UH Hm) σ) (hi' : IsIrredOn (Formalism.QuantumDeterminants.UH Hm) σ')
    {v : H} {v' : H'} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hc : ∀ g ∈ Formalism.QuantumDeterminants.UH Hm, ⟪v, σ g v⟫_ℂ = ⟪v', σ' g v'⟫_ℂ) :
    ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ g ∈ Formalism.QuantumDeterminants.UH Hm, ∀ y, U (σ' g y) = σ g (U y) := by sorry
