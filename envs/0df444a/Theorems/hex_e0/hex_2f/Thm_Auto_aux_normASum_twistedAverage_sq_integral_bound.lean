-- Prove2me | Theorems.hex_e0.hex_2f.Thm_Auto_aux_normASum_twistedAverage_sq_integral_bound
-- name    : Auto.aux_normASum_twistedAverage_sq_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:08.325718+00:00
-- url     : https://prove2.me/theorems/e02f5ba9-8064-52e6-b8b2-f1c2157a69f9
-- title:
--   Auto: aux norm ASum twisted Average sq integral bound
-- statement:
--   The Auto construction uses the aux norm ASum twisted Average sq integral bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L541-L559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L541-L559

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

theorem Auto.aux_normASum_twistedAverage_sq_integral_bound {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (chi : ℝ → ℝ) (hchi : MemLp chi 2 volume) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      twistedAverage chi (fun i x ↦ f i x) x ^ 2) ≤
      (∫ s : ℝ, chi s ^ 2) *
        (∫ uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
          (∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) ^ 2) := by sorry
