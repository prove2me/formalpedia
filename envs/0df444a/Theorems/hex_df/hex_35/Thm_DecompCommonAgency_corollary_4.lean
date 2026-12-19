-- Prove2me | Theorems.hex_df.hex_35.Thm_DecompCommonAgency_corollary_4
-- name    : DecompCommonAgency.corollary_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:20.09085+00:00
-- url     : https://prove2.me/theorems/df35313d-932d-5191-8292-d7db00139f76
-- title:
--   Corollary 4 -- aligned quitting and singleton ranges
-- statement:
--   Intrinsic-program solutions with all but one non-quit range singleton and common quit types admit a PBE.
--   Differences from the source:
--   - encoding: cardinality `n-1` -> finite-principal cardinality with natural subtraction; reason: the standing nonempty-principal assumption makes the boundary faithful.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the corollary uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Corollary 4, p. 16 (PDF 18)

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

theorem corollary_4 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (u : StaticPayoff ι O)
    (hstatic : ∀ i oi t, m.principalUtility i oi t = u i oi)
    (φ : (i : ι) → IntrinsicMechanism T (O i))
    (h : NonQuitRangesNonempty φ)
    (hopt : ∀ i, P2IOptimal m u i (intrinsicRangeProfile φ h) (φ i))
    (hsingle : ∃ N' : Finset ι, N'.card = Fintype.card ι - 1 ∧
      ∀ i ∈ N', (nonQuitRange (φ i)).Subsingleton)
    (hquit : ∀ i j, {t | φ i t = none} = {t | φ j t = none}) :
    ∃ σ : IntrinsicAgentStrategy ι T O,
      IsIntrinsicPBE m u (intrinsicRangeProfile φ h) σ := by sorry

end DecompCommonAgency
