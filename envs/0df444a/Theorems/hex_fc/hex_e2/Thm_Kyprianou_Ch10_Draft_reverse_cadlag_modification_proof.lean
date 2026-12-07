-- Prove2me | Theorems.hex_fc.hex_e2.Thm_Kyprianou_Ch10_Draft_reverse_cadlag_modification_proof
-- name    : Kyprianou.Ch10.Draft.reverse_cadlag_modification_proof
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:56:17.311027+00:00
-- url     : https://prove2.me/theorems/fce2d398-a5bc-5e33-a590-998b559839bb
-- title:
--   Block G assembly: cadlag modification of an a.s.-cadlag CSBP (rational-skeleton construction)
-- statement:
--   Assembly of the cadlag modification for the reverse Lamperti direction: every CSBP Y with branching, path-Markov, almost surely cadlag paths and identified mechanism T has a modification Y' with the same laws, right-continuous paths at every time for every sample point, keeping the branching, path-Markov and identified-mechanism packages, with reverse-Lamperti values agreeing almost surely under each law. The modification is the rational-skeleton construction: the rational skeleton is extended by its rational right limit where it extends to a cadlag function, and set to zero otherwise. Assembled from the banked blocks: the S-Borel lemma (TC'''), the extension maps, the rational skeleton and modification, the uniform null set, and the branching, path-Markov, mechanism and Lamperti transfers.
-- source:
--   Ch10 BUILD 6, SCOPE.md §2 Block G; lamperti-r1r2/r1-spike/VERDICT.md (rational-skeleton construction)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- G1 (Block G assembly): cadlag modification of an a.s.-cadlag CSBP.
Every CSBP Y with branching, path-Markov, a.s. cadlag paths and identified
mechanism T has a modification Y' : CSBPRaw Ω with the same laws, whose
paths are right-continuous at every time for every ω, which keeps the
branching / path-Markov / identified-mechanism packages, and whose
lampertiReverse values agree with Y's almost surely under each law.
The construction is the rational-skeleton construction: take the rational
skeleton Φ ω = (Y.process q ω) for q in ℚ≥0; if Φ ω extends to a cadlag
function, Y' at time t is the rational right-limit extension of Φ ω at t,
and otherwise Y' is 0. On any cadlag path the extension equals the path
pointwise, so the a.e. cadlag set carries the agreement. The set S of
cadlag skeletons is Borel by the TC''' criterion (two-clustering, countable
separation, rational right-continuity). Left limits are not needed. -/
theorem Kyprianou.Ch10.Draft.reverse_cadlag_modification_proof :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
        Kyprianou.Ch10.HasBranching Y →
        Kyprianou.Ch10.HasPathMarkov Y →
        Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y →
        Kyprianou.Ch10.HasIdentifiedMechanism Y T →
        ∃ Y' : Kyprianou.Ch10.CSBPRaw Ω,
          (∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x) ∧
          (∀ (ω : Ω) (t : Kyprianou.Ch10.Time),
            Tendsto (fun s : Kyprianou.Ch10.Time => Y'.process s ω)
              (nhdsWithin t (Set.Ici t)) (nhds (Y'.process t ω))) ∧
          Kyprianou.Ch10.HasBranching Y' ∧
          Kyprianou.Ch10.HasPathMarkov Y' ∧
          Kyprianou.Ch10.HasIdentifiedMechanism Y' T ∧
          (∀ x : Kyprianou.Ch10.Time, ∀ᵐ ω ∂ Y.law x, ∀ t : Kyprianou.Ch10.Time,
            Kyprianou.Ch10.lampertiReverse Y' ω t =
              Kyprianou.Ch10.lampertiReverse Y ω t) := by
  sorry
