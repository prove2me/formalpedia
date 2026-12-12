-- Prove2me | Theorems.hex_e9.hex_6a.Thm_FuzzyExtractors_ImprovedJSFull_uniform_interpolation
-- name    : FuzzyExtractors.ImprovedJSFull.uniform_interpolation
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T04:49:46.098934+00:00
-- url     : https://prove2.me/theorems/e96a1da7-a347-5692-91cf-544952f07a2a
-- title:
--   Polynomial-time reconstruction of the low polynomial in Step 3 of the improved Juels–Sudan sketch
-- statement:
--   A single deterministic polynomial-time multitape algorithm takes a presented finite field, a list of $s$ distinct received elements, and any $t$ sketch symbols with $t\le s$. It returns a polynomial $h$ of natural degree at most $s$. Its specification is the following dichotomy.
--
--   * If no polynomial $L$ of degree less than $s-t$ agrees with the prescribed high polynomial $G$ on at least $s-t/2$ received points, it returns zero.
--   * Otherwise it returns $G-L$ for such a polynomial $L$.
--
--   This covers arbitrary sketches and the zero polynomial convention. It prepares the polynomial for Step 4 without assuming access to a Reed–Solomon decoder.
--
--   **Formalization note** The input and output use the Uniform formats. The Eff predicate includes polynomial running time on all encodings and correctness for all polynomial-basis presentations. The agreement inequality is written with doubled integer counts.
-- source:
--   Algorithmic refinement for https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62, Step 3 of Construction 5, Theorem 6.1, Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22. The explicit polynomial-time machine and extended Euclidean implementation are auxiliary to that construction.

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform FuzzyExtractors.ImprovedJS

theorem FuzzyExtractors.ImprovedJSFull.uniform_interpolation :
    ∃ f : ∀ w : W, List w.F × List w.F → Polynomial w.F,
      Eff (lst elt ⊗ₑ lst elt) poly f ∧
      ∀ (w : W) (s t : ℕ), t ≤ s → ∀ (xs : List w.F), xs.length = s → xs.Nodup →
      ∀ (a : Fin t → w.F), let h := f w (xs,List.ofFn a)
      h.natDegree ≤ s ∧
      (((¬ ∃ low, Step3Cond s t a xs.toFinset low) ∧ h = 0) ∨
       ∃ low, Step3Cond s t a xs.toFinset low ∧ h = pHigh s t a - low) := by sorry
