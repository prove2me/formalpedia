-- Prove2me | Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
-- name    : Auto.aux_windowRescale_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:23:14.808788+00:00
-- url     : https://prove2.me/theorems/dd1faad2-3259-5a13-9687-383306fef7ec
-- title:
--   Auto: aux window Rescale integrable
-- statement:
--   The `L¹`-normalized rescaling of a Schwartz window is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1961-L1965
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1961-L1965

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

theorem Auto.aux_windowRescale_integrable (phi : SchwartzMap ℝ ℝ)
    (t : ℝ) (ht : 0 < t) :
    Integrable (aux_windowRescale phi t) := by sorry
