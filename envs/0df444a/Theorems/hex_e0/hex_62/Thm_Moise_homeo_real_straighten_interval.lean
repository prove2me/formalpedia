-- Prove2me | Theorems.hex_e0.hex_62.Thm_Moise_homeo_real_straighten_interval
-- name    : Moise.homeo_real_straighten_interval
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T15:23:24.982508+00:00
-- url     : https://prove2.me/theorems/e0620e52-a128-5f14-b019-32ad8ceb8bd2
-- title:
--   Straightening an injective continuous map [0,1] -> R by a homeomorphism of R
-- statement:
--   If g:[0,1]->R is continuous and injective, there is a homeomorphism phi of R with phi(g(t)) = t for all t in [0,1].
-- source:
--   child lemma of Moise.tame_arc_2d

import Mathlib

theorem Moise.homeo_real_straighten_interval
    (g : unitInterval → ℝ) (hg : Continuous g) (hinj : Function.Injective g) :
    ∃ φ : ℝ ≃ₜ ℝ, ∀ t, φ (g t) = (t : ℝ) := by sorry
