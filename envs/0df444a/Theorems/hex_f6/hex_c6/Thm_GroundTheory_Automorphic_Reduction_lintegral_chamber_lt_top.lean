-- Prove2me | Theorems.hex_f6.hex_c6.Thm_GroundTheory_Automorphic_Reduction_lintegral_chamber_lt_top
-- name    : GroundTheory.Automorphic.Reduction.lintegral_chamber_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:22.864219+00:00
-- url     : https://prove2.me/theorems/f6c6c72d-18fe-5486-931a-196a49f33a5a
-- title:
--   Reduction: lintegral chamber lt top
-- statement:
--   The Reduction construction uses the lintegral chamber lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L120-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L120-L224

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction

theorem GroundTheory.Automorphic.Reduction.lintegral_chamber_lt_top (m : ℕ) {e : ℝ} (he : 1 ≤ e) (L α β : ℝ) :
    ∫⁻ x : Fin (m + 1) → ℝ,
      {x : Fin (m + 1) → ℝ | (∀ l : Fin m, L ≤ x l.castSucc - x l.succ) ∧
        α ≤ ∑ i, x i ∧ ∑ i, x i ≤ β}.indicator
        (fun x => ENNReal.ofReal (exp (-(e * ∑ p : StrictUpperIndex (Fin (m + 1)),
          (x p.1.1 - x p.1.2))))) x < ⊤ := by sorry
