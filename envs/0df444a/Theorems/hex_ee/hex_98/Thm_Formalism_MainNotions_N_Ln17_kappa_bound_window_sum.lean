-- Prove2me | Theorems.hex_ee.hex_98.Thm_Formalism_MainNotions_N_Ln17_kappa_bound_window_sum
-- name    : Formalism.MainNotions.N.Ln17.kappa_bound_window_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:32:19.004228+00:00
-- url     : https://prove2.me/theorems/ee9867e3-aa3c-5b3d-a242-60d6746dea76
-- title:
--   Ln17: kappa bound window sum
-- statement:
--   The Ln17 construction uses the kappa bound window sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L168-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SumPadicValIntWindowLe.lean#L168-L231

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17

theorem Formalism.MainNotions.N.Ln17.kappa_bound_window_sum (l : ℕ) (hl : 11 ≤ l) (ell S h : ℕ) (a : Fin ell → ℤ)
    (ha : ∀ k, ∀ i ∈ Finset.Ico (a k) (a k + S), i ≠ 0 ∧ |i| ≤ (h : ℤ))
    (JS : Finset ℤ) (hJS : JS ⊆ Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S)) :
    (ell ≤ 3 → (((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) : ℕ) : ℝ)) ≤
      13 * S + 3 * Real.logb l (2 * (h : ℝ)) + 3) ∧
    (∀ R : ℕ, 1 ≤ R → ell ≤ R → (((ell + ∑ i ∈ JS.erase 0, (ell + 1 + padicValInt l i) : ℕ) : ℝ)) ≤
      3 * (R : ℝ) ^ 2 * (S + 1 + Real.logb l (2 * (h : ℝ)))) := by sorry
