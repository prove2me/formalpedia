-- Prove2me | Theorems.hex_ff.hex_47.Thm_OAI_PiExponent_AdmissibleMatrixInterpolation_General_globalInterpolation
-- name    : OAI.PiExponent.AdmissibleMatrixInterpolation.General.globalInterpolation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:02:35.329681+00:00
-- url     : https://prove2.me/theorems/ff47eb36-ec0e-579e-9524-a9a09224826c
-- title:
--   Global interpolation for a fixed integer base and approximation exponent greater than one
-- statement:
--   Fix a base $b$ and an approximation exponent $\nu>1$. For every admissible data set in the fixed-base construction, and for every real $L$, there is a height $H\ge L$ at which the linear interpolation map is surjective. This supplies the nonzero minors used in the determinant comparison.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/AdmissibleMatrixGeometry.lean#L50-L53

import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

theorem OAI.PiExponent.AdmissibleMatrixInterpolation.General.globalInterpolation {restrictedBase : ℕ} :
    PiNormality.RestrictedComparison.GlobalInterpolationStatement restrictedBase := by sorry
