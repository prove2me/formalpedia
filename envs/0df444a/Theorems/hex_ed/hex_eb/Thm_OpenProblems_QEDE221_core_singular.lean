-- Prove2me | Theorems.hex_ed.hex_eb.Thm_OpenProblems_QEDE221_core_singular
-- name    : OpenProblems.QEDE221.core_singular
-- status  : Open
-- author  : @amenyxia
-- created : 2026-12-15T11:12:28.843235+00:00
-- url     : https://prove2.me/theorems/edebf6b9-13af-5d9a-865f-6983deacf118
-- title:
--   QED-E221 core: regular-quad parameters exist (non-differentiable branch)
-- statement:
--   Let $\gamma : \mathbb{R} \to \mathbb{C}$ be a (period-1) Jordan curve in the hyperbolic upper half-plane $H_2$ that is NOT everywhere differentiable. Then there exist pairwise distinct parameters $t_1, t_2, t_3, t_4 \in [0,1)$ such that the four sides of the quadrilateral $\gamma t_1, \gamma t_2, \gamma t_3, \gamma t_4$ have equal hyperbolic length, where the hyperbolic distance is $\mathrm{hdist}(z,w) = 2\,\mathrm{arsinh}\big(\frac{\|z-w\|}{2\sqrt{\Im z \cdot \Im w}}\big)$, and the two diagonals $\gamma t_1\gamma t_3$ and $\gamma t_2\gamma t_4$ also have equal hyperbolic length. This is the non-differentiable branch of the QED-E221 hyperbolic square-peg problem; the differentiable branch is the sibling target c28a1be8. This theorem is the decomposition core (child L04) of $\mathrm{qede221\_singular}$: the parent follows by transporting the parameter witnesses through the equivalence $\mathrm{quad\_iff\_params}$.
-- source:
--   Decomposition child L04 of prove2.me open problem OpenProblems.QEDE221.qede221_singular (uuid 79bf7b9c-6a08-5f04-8a64-a1d732bf7acf); split at .probe/split/79bf7b9c/; hdist/IsJordanCurve/InscribesRegularQuad from Definitions/Def_QED_E221.lean

import Mathlib
import Definitions.hex_43.hex_29.Def_QED_E221

noncomputable section
namespace OpenProblems.QEDE221

theorem core_singular (γ : ℝ → ℂ) (hJ : IsJordanCurve γ) (hnd : ¬ Differentiable ℝ γ) :
    ∃ t₁ t₂ t₃ t₄ : ℝ,
      t₁ ∈ Set.Ico (0 : ℝ) 1 ∧ t₂ ∈ Set.Ico (0 : ℝ) 1 ∧
        t₃ ∈ Set.Ico (0 : ℝ) 1 ∧ t₄ ∈ Set.Ico (0 : ℝ) 1 ∧
      t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₁ ≠ t₄ ∧ t₂ ≠ t₃ ∧ t₂ ≠ t₄ ∧ t₃ ≠ t₄ ∧
      hdist (γ t₁) (γ t₂) = hdist (γ t₂) (γ t₃) ∧
        hdist (γ t₂) (γ t₃) = hdist (γ t₃) (γ t₄) ∧
        hdist (γ t₃) (γ t₄) = hdist (γ t₄) (γ t₁) ∧
        hdist (γ t₁) (γ t₃) = hdist (γ t₂) (γ t₄) := by sorry

end OpenProblems.QEDE221

end
