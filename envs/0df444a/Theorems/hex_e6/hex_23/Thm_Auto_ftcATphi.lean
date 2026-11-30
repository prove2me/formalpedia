-- Prove2me | Theorems.hex_e6.hex_23.Thm_Auto_ftcATphi
-- name    : Auto.ftcATphi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:12.638178+00:00
-- url     : https://prove2.me/theorems/e623f8ce-eab8-5673-854e-a05dc8ca2ed3
-- title:
--   Auto: ftc ATphi
-- statement:
--   **Lemma.**
--
--   Let $x\in \mathbb{R}^n$, $\phi$ a Schwartz function,  $t\in [2^k, 2^{k+1}]$, $k\in \mathbb{Z}$. Let
--   $a(t)=A_t(\phi)(x)$. Then
--
--   $$
--   \|ta'(t)\|_{L^2(t\in [2^k, 2^{k+1}],\tfrac{dt}{t})}^2 = \int_{1}^2 |A_{2^k
--   t}(T\phi)(x)|^2\,\tfrac{dt}{t}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1439-L1484
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1439-L1484

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.ftcATphi {n : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    (∫ t : ℝ in Set.Icc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
      |t * deriv (fun s ↦
        twistedAverageAtScale s (fun u ↦ phi u) (fun i y ↦ f i y) x) t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2,
        |twistedAverageAtScale ((2 : ℝ) ^ k * t) (aux_tBump phi)
          (fun i y ↦ f i y) x| ^ 2 * t⁻¹ := by sorry
