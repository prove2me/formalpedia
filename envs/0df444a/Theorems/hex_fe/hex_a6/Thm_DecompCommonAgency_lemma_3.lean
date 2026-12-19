-- Prove2me | Theorems.hex_fe.hex_a6.Thm_DecompCommonAgency_lemma_3
-- name    : DecompCommonAgency.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.232087+00:00
-- url     : https://prove2.me/theorems/fea602e5-dd45-57b1-8a22-bd389fb04296
-- title:
--   Lemma 3 -- one-sided derivatives of maxima (corrected: existence in the infinite case)
-- statement:
--   Finite maxima of C1 functions have right derivative at least the left derivative. The infinite-family conclusion holds when the displayed one-sided derivatives exist.
--   Differences from the source:
--   - correction: the infinite-family clause compares derivatives without assuming they exist -> Lean requires both one-sided derivatives at every interior point; reason: otherwise the printed comparison is undefined.
-- source:
--   arXiv:2604.23971v1, Lemma 3, Online Appendix p. 2 (PDF 49)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem lemma_3 :
    (∀ {J : Type uJ} [Finite J] [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      ∀ x ∈ Ioo a b, ∃ dplus dminus,
        HasRightDerivAt g dplus x ∧ HasLeftDerivAt g dminus x ∧ dminus ≤ dplus) ∧
    (∀ {J : Type uJ} [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      (∀ x ∈ Ioo a b, ∃ dplus dminus,
        HasRightDerivAt g dplus x ∧ HasLeftDerivAt g dminus x) →
      ∀ x ∈ Ioo a b, ∀ dplus dminus,
        HasRightDerivAt g dplus x → HasLeftDerivAt g dminus x → dminus ≤ dplus) := by sorry

end DecompCommonAgency
