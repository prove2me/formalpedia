-- Prove2me | Theorems.hex_e0.hex_3a.Thm_PalomarALCS_zero_class
-- name    : PalomarALCS.zero_class
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:02.087689+00:00
-- url     : https://prove2.me/theorems/e03a4101-a41d-5f7a-bd62-5fe46cdeae38
-- title:
--   Palomar ALCS: zero class
-- statement:
--   **Theorem 1.5** (`thm:p-infty-zero-class`): every abstract linear control system with
--   `p = ∞` is zero-class, `‖Φ t‖ → 0` as `t → 0⁺`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/Solution.lean#L33-L51
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/Solution.lean#L33-L51

module
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
public import Definitions.hex_24.hex_ee.Def_ALCS_Solution
public import Theorems.hex_70.hex_00.Thm_ALCS_zero_class

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
open PalomarALCS
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
local notation "L∞(ℝ₊; " U ")" => Lp U ∞ (volume.restrict (Set.Ici (0 : ℝ)))

theorem PalomarALCS.zero_class
    (T : ℝ → X →L[𝕜] X)
    (Φ : ℝ → L∞(ℝ₊; U) →L[𝕜] X)
    -- `T` is a strongly continuous semigroup on `X`:
    (hT_zero : T 0 = ContinuousLinearMap.id 𝕜 X)
    (hT_semigroup : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → T (t + s) = (T t).comp (T s))
    (hT_cont : ∀ x : X, Tendsto (fun t => T t x) (𝓝[≥] 0) (𝓝 x))
    -- concatenation identity `Φ_{τ+t} (u ◇_τ v) = T_t (Φ_τ u) + Φ_t v`,
    -- where `w` represents the concatenation `u ◇_τ v`:
    (hΦ_concat : ∀ τ t : ℝ, 0 ≤ τ → 0 ≤ t →
      ∀ u v w : L∞(ℝ₊; U),
      (⇑w =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
        (fun s => if s < τ then u s else v (s - τ))) →
      Φ (τ + t) w = T t (Φ τ u) + Φ t v) :
    Tendsto (fun t => ‖Φ t‖) (𝓝[≥] 0) (𝓝 0) := by sorry
