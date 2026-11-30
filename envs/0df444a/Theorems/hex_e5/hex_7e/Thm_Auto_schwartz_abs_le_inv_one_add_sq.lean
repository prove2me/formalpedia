-- Prove2me | Theorems.hex_e5.hex_7e.Thm_Auto_schwartz_abs_le_inv_one_add_sq
-- name    : Auto.schwartz_abs_le_inv_one_add_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:20:12.274125+00:00
-- url     : https://prove2.me/theorems/e57ec9b1-8cad-5469-8a1a-2d89bda5acac
-- title:
--   Auto: schwartz abs le inv one add sq
-- statement:
--   The Auto construction uses the schwartz abs le inv one add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1209-L1222
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L1209-L1222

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

theorem Auto.schwartz_abs_le_inv_one_add_sq (tau : SchwartzMap ℝ ℝ) :
    ∀ u : ℝ, |tau u| ≤
      (SchwartzMap.seminorm ℝ 0 0 tau + SchwartzMap.seminorm ℝ 2 0 tau) *
        (1 + u ^ 2)⁻¹ := by sorry
