-- Prove2me | Theorems.hex_e9.hex_9a.Thm_Auto_aux_normASum_twistedAverage_memLp
-- name    : Auto.aux_normASum_twistedAverage_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:48:53.335399+00:00
-- url     : https://prove2.me/theorems/e99a899e-b943-4489-9481-42801b8ea4e4
-- title:
--   Auto: aux norm ASum twisted Average mem Lp
-- statement:
--   The Auto construction uses the aux norm ASum twisted Average mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L474-L487
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L474-L487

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

theorem Auto.aux_normASum_twistedAverage_memLp {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    MemLp (twistedAverage chi (fun i x ↦ f i x)) 2 volume := by sorry
