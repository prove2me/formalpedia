-- Prove2me | Theorems.hex_e9.hex_ff.Thm_QStateSearch_QS4_uniformSphere_facts
-- name    : QStateSearch.QS4.uniformSphere_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:45:40.042206+00:00
-- url     : https://prove2.me/theorems/e9ff5e61-1c7f-4e16-8dbb-b038149ff3fc
-- title:
--   Basic facts on the uniform measure on the unit sphere of $\mathbb C^D$
-- statement:
--   Let $\mu_D$ be the uniform (normalized rotation-invariant) measure on the unit sphere of $\mathbb C^D$, viewed as a measure on $\mathbb C^D$. Then
--
--   1. $\mu_D$-almost every $\psi$ has $\|\psi\|=1$;
--   2. $\mu_D$ is a finite measure;
--   3. if $D\ge1$, $\mu_D$ is a probability measure.
--
--   These are the basic facts needed to treat $\Psi\leftarrow\mu_D$ as a random unit vector (Haar-random state) in the expectations of Lemma 3 and Theorem 4.
--
--   **Formalization Note.** $\mu_D$ is `uniformSphere D`, the normalized `toSphere` measure of Lebesgue measure pushed forward along the inclusion of the sphere; for $D=0$ it is the zero measure.
-- source:
--   Barhoush, Quantum State Search with Classical Interactive Advice, arXiv:2610.25657 (STOC 2027 submission #1334), Section 2.4, p.10 (mu_D the Haar measure), and Section 3, p.11.

import Mathlib
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere
open MeasureTheory OptimalSpectrum.Entangled

namespace QStateSearch.QS4

theorem uniformSphere_facts (D : ℕ) :
    (∀ᵐ ψ ∂(uniformSphere D), ‖ψ‖ = 1) ∧ IsFiniteMeasure (uniformSphere D) ∧
      (1 ≤ D → IsProbabilityMeasure (uniformSphere D)) := by sorry

end QStateSearch.QS4
