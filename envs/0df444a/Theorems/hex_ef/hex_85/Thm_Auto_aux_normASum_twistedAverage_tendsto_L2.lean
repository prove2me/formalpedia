-- Prove2me | Theorems.hex_ef.hex_85.Thm_Auto_aux_normASum_twistedAverage_tendsto_L2
-- name    : Auto.aux_normASum_twistedAverage_tendsto_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:34.500135+00:00
-- url     : https://prove2.me/theorems/ef85fa0a-e7e5-5908-82bf-a56c114da24a
-- title:
--   Auto: aux norm ASum twisted Average tendsto L2
-- statement:
--   The Auto construction uses the aux norm ASum twisted Average tendsto L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L561-L593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L561-L593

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

theorem Auto.aux_normASum_twistedAverage_tendsto_L2 {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℕ → ℝ → ℝ) (hchi : ∀ N, MemLp (chi N) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm (chi N) 2 volume) atTop (nhds 0)) :
    Tendsto (fun N ↦ eLpNorm (twistedAverage (chi N) (fun i x ↦ f i x)) 2 volume)
      atTop (nhds 0) := by sorry
