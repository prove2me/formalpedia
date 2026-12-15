-- Prove2me | Theorems.hex_f9.hex_47.Thm_Tao2026ADMM_cor_beta
-- name    : Tao2026ADMM.cor_beta
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:00.056195+00:00
-- url     : https://prove2.me/theorems/f94798bd-2cb3-5fae-8fdb-5ee2f643cb04
-- title:
--   Corollary 6.1: penalty scaling
-- statement:
--   If (x, y, z) is a unit-penalty orbit for theta1, theta2 with unique updates and beta > 0, then (x, y, beta z) is a penalty-beta orbit for beta theta1, beta theta2 with the same gamma, again with unique updates.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Corollary 6.1 (cor:beta)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem cor_beta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ₁ θ₂ : E → ℝ) (γ β : ℝ) (hβ : 0 < β) (x y z : ℕ → E)
    (h : IsADMMOrbit θ₁ θ₂ 1 γ x y z) (hu : HasUniqueUpdates θ₁ θ₂ 1 x y z) :
    IsADMMOrbit (β • θ₁) (β • θ₂) β γ x y (fun k => β • z k) ∧
      HasUniqueUpdates (β • θ₁) (β • θ₂) β x y (fun k => β • z k) := by
  sorry

end Tao2026ADMM
