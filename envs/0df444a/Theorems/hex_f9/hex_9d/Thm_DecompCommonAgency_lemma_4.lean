-- Prove2me | Theorems.hex_f9.hex_9d.Thm_DecompCommonAgency_lemma_4
-- name    : DecompCommonAgency.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.071553+00:00
-- url     : https://prove2.me/theorems/f99d2dda-9965-5df5-8251-2eccb0638e2d
-- title:
--   Lemma 4 -- regularity of finite and equi-Lipschitz envelopes
-- statement:
--   The maximum has all three stated regularity properties for finite C1 families and for infinite equi-Lipschitz families with finite pointwise supremum.
--   Differences from the source:
--   - encoding: an almost-everywhere derivative bound by an integrable nonnegative function -> `EnvelopeRegularity`; reason: direct predicate encoding of all three clauses.
-- source:
--   arXiv:2604.23971v1, Lemma 4, Online Appendix p. 3 (PDF 50)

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

theorem lemma_4 :
    (∀ {J : Type uJ} [Finite J] [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      EnvelopeRegularity g a b ∧
      ((∀ j, MonotoneOn (f j) (Icc a b)) → MonotoneOn g (Icc a b))) ∧
    (∀ {J : Type uJ} [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → EquiLipschitzOn f a b →
      (∀ x ∈ Icc a b, IsLUB ((fun j => f j x) '' Set.univ) (g x)) →
      EnvelopeRegularity g a b ∧
      ((∀ j, MonotoneOn (f j) (Icc a b)) → MonotoneOn g (Icc a b))) := by sorry

end DecompCommonAgency
