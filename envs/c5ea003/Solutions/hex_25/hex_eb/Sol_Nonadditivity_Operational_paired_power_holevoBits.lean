-- Prove2me | solution 1 for Nonadditivity.Operational.paired_power_holevoBits
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:51.075204+00:00
-- url     : https://prove2.me/submissions/66c23b37-a6ca-4638-9cb4-59aaa6635eb1

import Definitions.hex_65.hex_42.Def_CapacityGap_Operational
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity

namespace Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy
variable {ι ο κ η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ] [Fintype η]
private theorem holevo_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevo = S.holevo := by
  have ho : T.output = S.output := by
    funext ρ
    apply DensityMatrix.ext
    exact h ρ.matrix
  unfold holevo outputs
  rw [ho]
private theorem holevoBits_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevoBits = S.holevoBits := by
  rw [holevoBits, T.holevo_eq_of_map_eq S h]; rfl
end Nonadditivity.Channels.KrausChannel

/-! # Ordinary unassisted capacity in the regularized Holevo formulation

`FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
is the supremum over all positive tensor powers of the Holevo information per use.
Each block permits arbitrary input density matrices and all finite ensembles.
The coding-theorem identification with operational capacity is the HSW formula used in
the manuscript. The declarations here use its regularized Holevo side directly.
-/

noncomputable section

namespace Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology













open scoped Matrix Kronecker



section
variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

private theorem regroupPairs_kraus (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (n : ℕ) (k : PositiveTensorIndex (κ × η) n) (a : PositiveTensorIndex (ο × ν) n)
    (b : PositiveTensorIndex (ι × μ) n) :
    (positiveTensorPower (T.tensor S) n).kraus k a b =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).kraus
        (Nonadditivity.Operational.regroupPairs κ η n k) (Nonadditivity.Operational.regroupPairs ο ν n a) (Nonadditivity.Operational.regroupPairs ι μ n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower (T.tensor S) n).kraus k.1 a.1 b.1 *
      (T.kraus k.2.1 a.2.1 b.2.1 * S.kraus k.2.2 a.2.2 b.2.2) = _
    rw [ih]
    exact mul_mul_mul_comm _ _ _ _


end







section
variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]




end













end Nonadditivity.Operational

end

/-! # Ordinary unassisted capacity in the regularized Holevo formulation

`FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
is the supremum over all positive tensor powers of the Holevo information per use.
Each block permits arbitrary input density matrices and all finite ensembles.
The coding-theorem identification with operational capacity is the HSW formula used in
the manuscript. The declarations here use its regularized Holevo side directly.
-/



open Nonadditivity
open Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology













open scoped Matrix Kronecker




variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem solution [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) (n : ℕ) :
    (positiveTensorPower (T.tensor S) n).holevoBits =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).holevoBits := by
  let A := positiveTensorPower (T.tensor S) n
  let ei := Nonadditivity.Operational.regroupPairs ι μ n
  let eo := Nonadditivity.Operational.regroupPairs ο ν n
  rw [← holevoBits_reindex A ei eo]
  apply holevoBits_eq_of_map_eq
  intro X
  symm
  apply map_eq_of_kraus_equiv _ _ (Nonadditivity.Operational.regroupPairs κ η n)
  intro k
  ext a b
  simpa only [Equiv.apply_symm_apply] using
    (regroupPairs_kraus T S n ((Nonadditivity.Operational.regroupPairs κ η n).symm k)
      ((Nonadditivity.Operational.regroupPairs ο ν n).symm a) ((Nonadditivity.Operational.regroupPairs ι μ n).symm b)).symm
