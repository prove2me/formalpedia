-- Prove2me | Theorems.hex_dd.hex_3e.Thm_Auto_planeRescale_schwartzKernel_eq
-- name    : Auto.planeRescale_schwartzKernel_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:13:49.282669+00:00
-- url     : https://prove2.me/theorems/dd3e296c-57f4-47b1-9742-b6a5bc9e4efe
-- title:
--   Auto: plane Rescale schwartz Kernel eq
-- statement:
--   The preceding coordinate identity remains available after replacing the
--   physical kernel by any bundled Schwartz representative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3775-L3791
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3775-L3791

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.planeRescale_schwartzKernel_eq
    (s : ℝ) (psi : ℝ → ℝ) (K : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hK : ∀ u : EuclideanSpace ℝ (Fin 2), K u = integralFctKernel psi u)
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_planeRescale s
      (fun v : RealPlane => K (WithLp.toLp 2 ![v.1, v.2]))
      (u 0, u 1) =
      aux_integralFctKernelAtScale s psi u := by sorry
