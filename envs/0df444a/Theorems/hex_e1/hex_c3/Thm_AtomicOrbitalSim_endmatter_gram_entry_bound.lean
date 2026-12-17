-- Prove2me | Theorems.hex_e1.hex_c3.Thm_AtomicOrbitalSim_endmatter_gram_entry_bound
-- name    : AtomicOrbitalSim.endmatter_gram_entry_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:29.535364+00:00
-- url     : https://prove2.me/theorems/e1c37ed2-4ba3-5d5c-b46f-a48ab3df9ddf
-- title:
--   Gram-matrix entry bound (End Matter): $|S_{Ii,Jj}|\le\beta^2\int e^{-\zeta|r_I-r|}e^{-\zeta|r_J-r|}dr\le(8\pi\beta^2/\zeta^3)e^{-\zeta|r_I-r_J|/2}$
-- statement:
--   Let $\beta,\zeta>0$, $a,b\in\mathbb R^3$, and let $f,g\in L^2(\mathbb R^3)$ satisfy the decay property (2) around $a$ and $b$ respectively. Then
--   $$\Big|\int fg\Big|\le\beta^2\int e^{-\zeta|a-r|}e^{-\zeta|b-r|}\,dr\le\frac{8\pi\beta^2}{\zeta^3}e^{-\zeta|a-b|/2}.$$
--   For an atomic-orbital set, $f=\chi_{Ii}$, $g=\chi_{Jj}$, $a=r_I$, $b=r_J$ give the bound on the off-diagonal Gram entries $|S_{Ii,Jj}|$.
--
--   Differences from the source:
--   - generalization: the off-diagonal entries S_{Ii,Jj} of the Gram matrix of an atomic-orbital set → ∫ f g for any two L² functions f, g with the decay property (2) around centres a, b (normalization not assumed; a = b and diagonal entries allowed); reason: the display uses only the pointwise bounds |χ(r)| ≤ β e^{−ζ|r−r_I|}, which follow from (2) and square integrability; S_{Ii,Jj} is the instance f = χ_Ii, g = χ_Jj
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, End Matter (Gram-matrix entry bound), p. 7

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

open MeasureTheory

namespace AtomicOrbitalSim

/-- Gram-matrix entry bound (arXiv:2610.00950v1, End Matter, p. 7). Let `f, g ∈ L²(ℝ³)` satisfy the
decay property (2) with parameters `β, ζ > 0` around centres `a` and `b` respectively (for the
Gram matrix of an atomic-orbital set: `f = χ_{Ii}`, `g = χ_{Jj}`, `a = r_I`, `b = r_J`). Then
`|⟨f|g⟩| ≤ β² ∫ e^{−ζ|a − x|} e^{−ζ|b − x|} dx ≤ (8πβ²/ζ³) e^{−ζ|a − b|/2}`. -/
theorem endmatter_gram_entry_bound (a b : E3) (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (f g : E3 → ℝ) (hf : MemLp f 2) (hg : MemLp g 2)
    (hfd : HasDecay f a β ζ) (hgd : HasDecay g b β ζ) :
    |∫ x, f x * g x| ≤
        β ^ 2 * ∫ x, Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) ∧
      β ^ 2 * ∫ x, Real.exp (-ζ * ‖a - x‖) * Real.exp (-ζ * ‖b - x‖) ≤
        8 * Real.pi * β ^ 2 / ζ ^ 3 * Real.exp (-ζ * ‖a - b‖ / 2) := by sorry

end AtomicOrbitalSim
