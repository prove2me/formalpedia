-- Prove2me | Theorems.hex_ee.hex_09.Thm_WeldedTreeHard_proposition_2_7
-- name    : WeldedTreeHard.proposition_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:27.930647+00:00
-- url     : https://prove2.me/theorems/ee0932bc-c8b9-578e-a68f-c3166ee51943
-- title:
--   Proposition 2.7 — ‖(pC_x − 1)|I⟩‖² = 2/(N − |I| + 1), and ‖(pC_x − 1)ζ‖ ≤ √(2/(N − r + 1))‖ζ‖ with an orthogonal record
-- statement:
--   (1) If $I$ is an injective database over $[N]$ with $I(x)=y$, then $\|(pC_x-1)|I\rangle\|^2=2/(N-|I|+1)$.
--   (2) Fix $x$ and $r\le N$. If $\zeta$ is a vector on $(W\times[N])\otimes\mathcal I_N$ supported on basis states $|w,y\rangle|I\rangle$ with $I(x)=y$ (the record $|I(x)\rangle$ held in the $[N]$ subregister of the algorithm register) and $|I|\le r$, then $\|(1\otimes(pC_x-1))\zeta\|\le\sqrt{2/(N-r+1)}\,\|\zeta\|$.
--
--   Differences from the source:
--   - reading: "ζ supported on databases I with x ∈ Dom(I) and |I| ≤ r, with an orthogonal record |I(x)⟩ in a subregister of the algorithm register" → ζ on (W × [N]) ⊗ I_N supported on |w, y⟩|I⟩ with I(x) = y and |I| ≤ r; reason: the form ζ = Σ_{y,I⊥}(ζ_{y,I⊥} ⊗ |y⟩)_A|I⊥[x → y]⟩_I of the proof (p. 9)
--   - encoding: r → r ≤ N; reason: databases over [N] have |I| ≤ N; for r > N the bound 2/(N − r + 1) is undefined or negative
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Proposition 2.7, p. 9

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Proposition 2.7** (Miloschewsky–Podder, arXiv:2609.20651v1, Proposition 2.7, p. 9). Let `x, y ∈ [N]` and
`I` be an injective database over `[N]` such that `I(x) = y`, and `I_⊥ = I \ {(x, y)}`. Then
`‖(pC_x − 1)|I⟩‖² = 2/(N − |I| + 1)`. More generally, fix `x` and let `ζ` be a vector supported on databases
`I` with `x ∈ Dom(I)` and `|I| ≤ r`, with an orthogonal record `|I(x)⟩` in a subregister of the algorithm
register. Then `‖(pC_x − 1)ζ‖ ≤ √(2/(N − r + 1)) ‖ζ‖`.

**Formalization Note.** The second clause is for vectors on `(W × [N]) ⊗ I` (any finite `W`) supported on
basis states `|w, y⟩|I⟩` with `I(x) = y` and `|I| ≤ r` — the record `|I(x)⟩` is the `[N]` subregister, the
form `ζ = Σ_{y,I_⊥} (ζ_{y,I_⊥} ⊗ |y⟩)_A |I_⊥[x → y]⟩_I` of the proof (p. 9); `pC_x` acts on `I`. `r ≤ N`. -/
theorem proposition_2_7 (N : ℕ) :
    (∀ (I : InjDb N) (x y : Fin N), I x = some y →
      ‖(pC N x - 1) (WeldedPath.ket I)‖ ^ 2 = 2 / ((N : ℝ) - I.size + 1)) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (x : Fin N) (r : ℕ), r ≤ N →
    ∀ ζ : Hil ((W × Fin N) × InjDb N),
      (∀ p, ζ p ≠ 0 → p.2 x = some p.1.2 ∧ p.2.size ≤ r) →
      ‖liftLast (pC N x - 1) ζ‖ ≤ Real.sqrt (2 / ((N : ℝ) - r + 1)) * ‖ζ‖ := by sorry

end WeldedTreeHard
