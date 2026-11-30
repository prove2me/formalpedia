-- Prove2me | Theorems.hex_e5.hex_2b.Thm_Auto_aux_leftBumpOneShort_scaled_integralM_prefix
-- name    : Auto.aux_leftBumpOneShort_scaled_integralM_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:19.297151+00:00
-- url     : https://prove2.me/theorems/e52b9400-b8c8-59e0-80ae-c2d68efc4a79
-- title:
--   Auto: aux left Bump One Short scaled integral M prefix
-- statement:
--   The Auto construction uses the aux left Bump One Short scaled integral M prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6760-L6903
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6760-L6903

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShort_scaled_integralM_prefix
    {d J : ℕ} (hd : 1 ≤ d)
    (D P c : ℝ) (hD : 0 < D) (hc : 0 < c) (hPc : D * c = P)
    (psi : SchwartzMap ℝ ℝ) (a : ℤ → ℝ) (ha : SpacedSequence a)
    (f : ReductionNormalizedTuple (d + 1)) (hJ : 0 < J)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (Psi : WhitneyKernelData)
    (hPsi : Psi.kernel = fun v : RealPlane => c *
      integralFctKernel (fun x => psi x) (WithLp.toLp 2 ![v.1, v.2]))
    (E : Fin J → ℝ≥0∞)
    (henergy : ∀ j : Fin J,
      E j = ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
          (fun i x =>
            Auto.aux_aToLambda.transformedFunctions f.1 i x))) :
    ∑ j : Fin J, ENNReal.ofReal P * E j ≤
      ENNReal.ofReal (D * C_inductPositiveTermsReductionWhitney (d + 1)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent (d + 1)) := by sorry
