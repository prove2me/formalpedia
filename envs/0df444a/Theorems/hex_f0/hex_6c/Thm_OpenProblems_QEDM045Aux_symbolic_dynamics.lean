-- Prove2me | Theorems.hex_f0.hex_6c.Thm_OpenProblems_QEDM045Aux_symbolic_dynamics
-- name    : OpenProblems.QEDM045Aux.symbolic_dynamics
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:55:37.099872+00:00
-- url     : https://prove2.me/theorems/f06c119b-ab76-53e3-8c58-642111cfb63d
-- title:
--   A two-symbol horseshoe for the symmetric ABC flow
-- statement:
--   There is a two-symbol horseshoe (symbolic coding) for the time-1 map of the
--   ABC flow. Formally, for every flow $\Phi$ of the symmetric ABC vector field
--   $\dot x=\sin z+\cos y$, $\dot y=\sin x+\cos z$, $\dot z=\sin y+\cos x$, there is
--   $\varepsilon>0$ such that for every $n$ there is a map
--   $x:\{0,1\}^n\to(\mathbb R/2\pi\mathbb Z)^3$ taking values in the fundamental box
--   $[0,2\pi)^3$ whose $2^n$ points have pairwise $\varepsilon$-separated orbits
--   during times $k=0,\dots,n-1$. Equivalently, the time-1 map admits a 2-shift
--   symbolic dynamics with separation $\varepsilon$. This is the standard horseshoe
--   witness for positive topological entropy; it is stated as an Open child because
--   the explicit geometric construction for the ABC flow is the hard part.
-- source:
--   QED open problem QED-M045, https://floration.github.io/QED/#QED-M045 ; formalization notes in Definitions.Def_QED_M045 define Claim via Bowen's (n, epsilon)-separated-set characterization of topological entropy. The two-symbol coding formulation is the standard horseshoe witness for that characterization.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

set_option autoImplicit false

namespace OpenProblems.QEDM045Aux

open OpenProblems.QEDM045

/-- A two-symbol horseshoe (symbolic coding) for the time-1 map of the ABC flow. -/
theorem symbolic_dynamics (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ x : (Fin n → Bool) → R3,
      (∀ w, InBox (x w)) ∧
      ∀ w w', w ≠ w' → ∃ k : ℕ, k < n ∧
        ε < torusDist (Φ (k : ℝ) (x w)) (Φ (k : ℝ) (x w')) := by sorry

end OpenProblems.QEDM045Aux
