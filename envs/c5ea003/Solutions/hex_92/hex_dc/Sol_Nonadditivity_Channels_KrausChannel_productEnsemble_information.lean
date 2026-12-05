-- Prove2me | solution 1 for Nonadditivity.Channels.KrausChannel.productEnsemble_information
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:17:37.381773+00:00
-- url     : https://prove2.me/submissions/239aac47-99ee-4481-b24a-cafafda5c64b

import Definitions.hex_dd.hex_29.Def_CapacityGap_ProductOutputEnsembles
import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity
noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
theorem productEnsemble_average (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).average = e.average.tensor f.average := by
  unfold productEnsemble
  rw [StateEnsembles.Ensemble.ofFinite_average]
  apply DensityMatrix.ext
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [DensityMatrix.mixture_matrix, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply,
    StateEnsembles.Ensemble.average, smul_eq_mul, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
/-- The information of the product ensemble is the sum of the two informations. -/
private theorem productInformationCalculation (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).information = e.information + f.information := by
  have hw : (∑ ab : Fin e.size × Fin f.size,
      (e.weight ab.1 * f.weight ab.2) *
        ((e.state ab.1).vonNeumann + (f.state ab.2).vonNeumann)) =
      (∑ a, e.weight a * (e.state a).vonNeumann) +
        (∑ b, f.weight b * (f.state b).vonNeumann) := by
    simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ a b, (e.weight a * f.weight b) * (e.state a).vonNeumann =
          (e.weight a * (e.state a).vonNeumann) * f.weight b by intros; ring]
      simp [← Finset.mul_sum, f.weight_sum]
    · simp_rw [mul_assoc]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, e.weight_sum, one_mul]
  have ha := productEnsemble_average T S e f
  unfold productEnsemble at ha ⊢
  rw [StateEnsembles.Ensemble.ofFinite_average] at ha
  rw [StateEnsembles.Ensemble.ofFinite_information, ha, DensityMatrix.tensor_entropy]
  simp_rw [DensityMatrix.tensor_entropy]
  rw [hw]
  unfold StateEnsembles.Ensemble.information
  ring

end Channels.KrausChannel
end Nonadditivity
open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
theorem solution (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).information = e.information + f.information := by exact Nonadditivity.Channels.KrausChannel.productInformationCalculation T S e f
