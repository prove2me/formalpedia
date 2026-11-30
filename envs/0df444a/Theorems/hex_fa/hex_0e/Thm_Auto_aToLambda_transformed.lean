-- Prove2me | Theorems.hex_fa.hex_0e.Thm_Auto_aToLambda_transformed
-- name    : Auto.aToLambda_transformed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:16:20.272157+00:00
-- url     : https://prove2.me/theorems/fa0eaf42-84e1-5f88-bb97-b72f5f84f833
-- title:
--   Auto: a To Lambda transformed
-- statement:
--   The canonical, scale-independent successor-dimensional form of the
--   `A`-to-`Λ₁` identity.  Unlike `aToLambda`, this fixes
--   `transformedFunctions f` explicitly, which is needed when the kernel varies
--   under an integral or a parameterized family.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L765-L772
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L765-L772

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda

theorem Auto.aToLambda_transformed {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (fun y ↦ phi (y.1 0) * phi (y.2 0))
          (fun i x ↦ transformedFunctions f i x)) := by sorry
