-- Prove2me | solution 1 for InformationTheory.compProd_categorical_kl_le_marginal_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Harry_Xu
-- created : 2026-08-02T00:19:22.527042+00:00
-- url     : https://prove2.me/submissions/fefc37f7-2779-4294-a4c4-00e298c48f3a

import Theorems.hex_ae.hex_1b.Thm_InformationTheory_klDiv_compProd_self_eq_lintegral_of_ae
import Theorems.hex_71.hex_d5.Thm_InformationTheory_kernel_average_categorical_kl_le_marginal_entropy
import Theorems.hex_f4.hex_18.Thm_InformationTheory_categorical_toReal_klDiv_eq_sum
import Mathlib.Probability.Kernel.Posterior

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal BigOperators ProbabilityTheory

namespace InformationTheory

theorem _root_.solution
    {Alpha : Type} {mAlpha : MeasurableSpace Alpha}
    [StandardBorelSpace Alpha] [Nonempty Alpha]
    {k : ℕ} [NeZero k] (mu : Measure Alpha) [IsProbabilityMeasure mu]
    (kappa : Kernel Alpha (Fin k)) [IsMarkovKernel kappa] :
    (klDiv (mu ⊗ₘ kappa)
      (mu ⊗ₘ Kernel.const Alpha (kappa ∘ₘ mu))).toReal ≤
      ∑ a, Real.negMulLog ((kappa ∘ₘ mu).real {a}) := by
  let p : Measure (Fin k) := kappa ∘ₘ mu
  letI : IsProbabilityMeasure p := by
    dsimp [p]
    infer_instance
  have hac : ∀ᵐ x ∂mu, kappa x ≪ p := by
    apply Kernel.absolutelyContinuous_comp_of_absolutelyContinuous
      (ν := (Measure.count : Measure (Fin k)))
    exact Filter.Eventually.of_forall fun x ↦
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        have hsempty : s = ∅ := by simpa using hs
        simp [hsempty]
  have hlt : ∀ᵐ x ∂mu, klDiv (kappa x) p < ∞ := by
    filter_upwards [hac] with x hx
    exact lt_top_iff_ne_top.mpr (klDiv_ne_top hx Integrable.of_finite)
  have hmeas : AEMeasurable (fun x ↦ klDiv (kappa x) p) mu := by
    have htoReal_meas : AEMeasurable (fun x ↦ (klDiv (kappa x) p).toReal) mu := by
      let F : Alpha → ℝ := fun x ↦ ∑ a,
        (kappa x).real {a} *
          Real.log ((kappa x).real {a} / p.real {a})
      have hF_meas : Measurable F := by
        apply Finset.measurable_sum
        intro a _
        have hqa : Measurable (fun x ↦ (kappa x).real {a}) :=
          (Kernel.measurable_coe kappa (MeasurableSet.singleton a)).ennreal_toReal
        exact hqa.mul (Real.measurable_log.comp (hqa.div_const _))
      have heq : (fun x ↦ (klDiv (kappa x) p).toReal) =ᵐ[mu] F := by
        filter_upwards [hac] with x hx
        exact categorical_toReal_klDiv_eq_sum (kappa x) p hx
      exact hF_meas.aemeasurable.congr heq.symm
    apply AEMeasurable.congr (htoReal_meas.ennreal_ofReal) ?_
    filter_upwards [hlt] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [klDiv_compProd_self_eq_lintegral_of_ae mu kappa (Kernel.const Alpha p)
    (by simpa using hac)]
  simp only [Kernel.const_apply]
  rw [← integral_toReal hmeas hlt]
  exact kernel_average_categorical_kl_le_marginal_entropy mu kappa

end InformationTheory
