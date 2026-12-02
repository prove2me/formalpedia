-- Prove2me | Theorems.hex_e9.hex_6d.Thm_DeGiorgi_w11_ae_eq_ac_representative
-- name    : DeGiorgi.w11_ae_eq_ac_representative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:36.840092+00:00
-- url     : https://prove2.me/theorems/e96d10d8-8e55-5d75-8844-3630dd059019
-- title:
--   De Giorgi: w11 ae eq ac representative
-- statement:
--   For `u ∈ W^{1,1}(a,b)` with weak derivative `g`, `u` agrees a.e. with
--   `x ↦ C + ∫_a^x g(t) dt` for some constant `C`.
--
--   Proof: define `F(x) = ∫_a^x g`. By AC-IBP, `F` also has weak derivative `g` on `(a,b)`.
--   Then `u - F` has zero weak derivative. By `du_bois_reymond`, `u - F = D` a.e.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L419-L455
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L419-L455

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.w11_ae_eq_ac_representative
    {a b : ℝ} (hab : a < b) {u g : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      ∫ x in Ioo a b, u x * deriv φ x = -∫ x in Ioo a b, g x * φ x) :
    ∃ C : ℝ, u =ᵐ[volume.restrict (Ioo a b)]
      fun x => C + ∫ t in a..x, g t := by sorry
