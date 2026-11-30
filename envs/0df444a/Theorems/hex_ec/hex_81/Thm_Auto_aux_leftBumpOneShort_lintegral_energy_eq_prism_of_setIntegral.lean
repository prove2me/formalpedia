-- Prove2me | Theorems.hex_ec.hex_81.Thm_Auto_aux_leftBumpOneShort_lintegral_energy_eq_prism_of_setIntegral
-- name    : Auto.aux_leftBumpOneShort_lintegral_energy_eq_prism_of_setIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:16.322847+00:00
-- url     : https://prove2.me/theorems/ec81bcdd-0de8-5fc1-b930-deba544fc5d8
-- title:
--   Auto: aux left Bump One Short lintegral energy eq prism of set Integral
-- statement:
--   The nonnegative extended-real form of the preceding compact-parameter Fubini step.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4845-L4885
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L4845-L4885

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

theorem Auto.aux_leftBumpOneShort_lintegral_energy_eq_prism_of_setIntegral
    {d : ℕ} (K : ℝ → KKernel 1) (Kint : KKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (E : ℝ → ℝ≥0∞)
    (hKint : ∀ z : RealVector 1 × ℝ,
      Kint z = ∫ t : ℝ in Set.Icc (1 : ℝ) 2, K t z)
    (hInt : Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) =>
      K q.1 (q.2.1.2 - q.2.1.1, coordinateSum q.2.1.1 + coordinateSum q.2.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) q.2.1 q.2.2 h i))
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume))
    (hPint : Integrable (fun t : ℝ =>
      prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
        (fun i x => F i x)) (volume.restrict (Set.Icc (1 : ℝ) 2)))
    (hPnonneg : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      0 ≤ prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
        (fun i x => F i x))
    (hE : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
      E t = ENNReal.ofReal
        (prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
          (fun i x => F i x))) :
    ∫⁻ t in Set.Icc (1 : ℝ) 2, E t =
      ENNReal.ofReal
        (prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) Kint
          (fun i x => F i x)) := by sorry
