-- Prove2me | Theorems.hex_eb.hex_86.Thm_GlobalTheory_CircleSmooth_exists_lines_fderiv
-- name    : GlobalTheory.CircleSmooth.exists_lines_fderiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:50:11.77151+00:00
-- url     : https://prove2.me/theorems/eb86befa-0031-511b-af18-3f38e7e60ff7
-- title:
--   Circle Smooth: exists lines fderiv
-- statement:
--   The Circle Smooth construction uses the exists lines fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBall.lean#L350-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateEisensteinHolomorphicBall.lean#L350-L367

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicDerivative
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_b4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdOfFnEqSingle
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateEisensteinHolomorphicBall
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CircleSmooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
open GlobalTheory.Orb (archMat)
open GlobalTheory.UAut (IsSm)

theorem GlobalTheory.CircleSmooth.exists_lines_fderiv (h : IsCMExt F E σ) (hJ : IsHermND σ J) {k : ℕ} {γ : Fin k → ℝ → GAd σ J}
    (hγ : ∀ i, IsRealLine σ J (γ i)) :
    ∃ (ι : Type) (_ : Fintype ι) (δ : ι → ℝ → GAd σ J) (a : ι → (Fin k → ℝ) → ((Fin k → ℝ) →L[ℝ] ℂ)),
      (∀ j, IsRealLine σ J (δ j)) ∧ (∀ j, ContDiff ℝ ∞ (a j)) ∧ ∀ f, IsSm σ J f → ∀ (g : GAd σ J) (t : Fin k → ℝ),
        HasFDerivAt (fun t : Fin k → ℝ => f (g * (List.ofFn fun i => γ i (t i)).prod))
          (∑ j, lineDer (δ j) f (g * (List.ofFn fun i => γ i (t i)).prod) • a j t) t := by sorry
