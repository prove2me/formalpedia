-- Prove2me | Theorems.hex_f6.hex_00.Thm_NullConeReplica_uniform_mass_iff_exact_purity
-- name    : NullConeReplica.uniform_mass_iff_exact_purity
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:59:12.003107+00:00
-- url     : https://prove2.me/theorems/f6008fa0-e790-421d-8344-715714d9f378
-- title:
--   Uniform exact cap mass is equivalent to a positive purity floor
-- statement:
--   Let $Z_k,T_k$ be real quantities indexed by a filter. Suppose that eventually $Z_k>0$ and $mZ_k\leq T_k\leq Z_k$ for a fixed $m>0$. There is an eventual uniform bound $Z_k\leq B$ for some $B>0$ if and only if there is some $c>0$ such that eventually
--
--   $$
--   c\leq\frac{T_k}{Z_k^2}.
--   $$
--
--   This links eventual boundedness of the unnormalized mass to a positive lower bound on exact purity for finite compressions.
-- source:
--   Original Prove2Me replica comparison motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eq. (D.47), https://arxiv.org/html/2611.34924v1#A4.E47.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem NullConeReplica.uniform_mass_iff_exact_purity  {κ : Type*} {F : Filter κ}
    (Z T : κ → ℝ) {m : ℝ} (hm : 0 < m)
    (exactMoments : ∀ᶠ k in F, 0 < Z k ∧ m * Z k ≤ T k ∧ T k ≤ Z k) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ k in F, Z k ≤ B) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in F, c ≤ (T k) / (Z k)^2 := by sorry
