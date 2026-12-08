-- Prove2me | Theorems.hex_e4.hex_63.Thm_RegChannelRenyi_lemma_3_3
-- name    : RegChannelRenyi.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:10.738465+00:00
-- url     : https://prove2.me/theorems/e463fb1d-4c84-5358-a538-74e830b73654
-- title:
--   Lemma 3.3 (continuity of the variational expression): lim_{s↓0} C_s(E,F) = C_0(E,F)
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$. Then $\lim_{s\downarrow0}C_s(E,F)=C_0(E,F)$ (16), in $[-\infty,+\infty]$.
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.3, p. 4

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.3 (arXiv:2609.29885v1, p. 4): for `E, F ∈ CPTP(A,B)`,
`lim_{s↓0} C_s(E,F) = C_0(E,F)` (16). -/
theorem lemma_3_3 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : IsCPTP F) :
    Tendsto (fun s : ℝ => Cvar E F s) (𝓝[>] 0) (𝓝 (Cvar E F 0)) := by sorry

end RegChannelRenyi
