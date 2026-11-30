-- Prove2me | Theorems.hex_f3.hex_ae.Thm_Auto_aux_reductionGamma_orientation_last
-- name    : Auto.aux_reductionGamma_orientation_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:15.828867+00:00
-- url     : https://prove2.me/theorems/f3ae670f-5e1e-58eb-9212-878902b436a7
-- title:
--   Auto: aux reduction Gamma orientation last
-- statement:
--   The terminal geometric coordinate has orientation zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6338-L6345
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6338-L6345

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGamma_orientation_last {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    (aux_reductionGamma hn D h w b hb m).orientation (Fin.last 1) = 0 := by sorry
