-- Prove2me | Theorems.hex_fd.hex_4a.Thm_Kyprianou_Ch06_realMeshRewardRatioLimit
-- name    : Kyprianou.Ch06.realMeshRewardRatioLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:31:17.050731+00:00
-- url     : https://prove2.me/theorems/fd4a53a9-f3e6-5e70-870c-d97caceca0fd
-- title:
--   A convergent geometric killed mesh reward identifies the ratio of exponents
-- statement:
--   The sum of differences between geometric weighted survival marginals and their next-step mixed marginals tends to the ratio of the killing and reward exponents.
-- source:
--   Kyprianou (2006), Exercises 6.5 and 6.7; geometric killing on the ladder local-time mesh.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Ring
open Filter Set
open scoped Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem realMeshRewardRatioLimit (a b m : ℝ) (hb : 0 < b)
    (U V : ℝ → ℕ → ℝ)
    (hU : ∀ h : ℝ, 0 < h → ∀ n : ℕ, U h n = Real.exp (-h*b)^n)
    (hV : ∀ h : ℝ, 0 < h → ∀ n : ℕ, V h n = Real.exp (-h*a)*Real.exp (-h*b)^n)
    (hlim : Tendsto (fun h => ∑' n : ℕ, (U h n - V h n))
      (nhdsWithin 0 (Ioi 0)) (nhds m)) : b*m = a := by
  sorry
end Kyprianou.Ch06
