-- Prove2me | Theorems.hex_f9.hex_4b.Thm_Auto_aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension
-- name    : Auto.aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:58.923316+00:00
-- url     : https://prove2.me/theorems/f94bac23-87c3-5732-a4de-0e5e695de990
-- title:
--   Auto: aux augmented Last sandwich eq explicit tensor Square Extension
-- statement:
--   The terminal augmented sandwich with its base kernel written coordinatewise.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L497-L515
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L497-L515

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_augmentedLast_sandwich_eq_explicit_tensorSquareExtension
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j =
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (fun x =>
        (∏ q ∈ Finset.univ.filter (fun q => q < i),
          gammaGaussian γ q j (x.1 q, x.2 q)) *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
        ∏ q ∈ Finset.univ.filter (fun q => i < q),
          gammaGaussian γ q (j - 1) (x.1 q, x.2 q))
      (sigmaMultiplier γ ι i j) := by sorry
