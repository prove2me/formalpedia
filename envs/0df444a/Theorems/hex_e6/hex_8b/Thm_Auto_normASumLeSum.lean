-- Prove2me | Theorems.hex_e6.hex_8b.Thm_Auto_normASumLeSum
-- name    : Auto.normASumLeSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:12:46.908492+00:00
-- url     : https://prove2.me/theorems/e68baf1f-f37d-5d74-87df-a25112714e0a
-- title:
--   Auto: norm ASum Le Sum
-- statement:
--   **Lemma.**
--
--   If $\phi=\sum_{j=1}^\infty \phi_j$ holds in $L^2$ (with $L^2$ functions $\phi, \phi_j$), then
--
--   $$
--   \|A(\phi, \mathbf{f})\|_{L^2(\mathbb{R}^n)} \le \sum_{j=1}^\infty \|A({\phi_j},
--   \mathbf{f})\|_{L^2(\mathbb{R}^n)}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L713-L720
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L713-L720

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

theorem Auto.normASumLeSum {n : ℕ} (hn : 2 ≤ n) (phi : ℝ → ℝ) (phiJ : ℕ → ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (_hphi : MemLp phi 2 volume) (_hphiJ : ∀ j, MemLp (phiJ j) 2 volume)
    (_hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ j ∈ Finset.range N, phiJ j) 2 volume) atTop (nhds 0)) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
      ∑' j, eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume := by sorry
