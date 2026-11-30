-- Prove2me | Theorems.hex_ff.hex_02.Thm_GlobalTheory_CompanionTheory_GlLowest_lword_cons
-- name    : GlobalTheory.CompanionTheory.GlLowest.lword_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:25.273624+00:00
-- url     : https://prove2.me/theorems/ff0214eb-f8cb-5f06-851b-ed579de0837c
-- title:
--   Gl Lowest: lword cons
-- statement:
--   The Gl Lowest construction uses the lword cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L29-L30

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}

theorem GlobalTheory.CompanionTheory.GlLowest.lword_cons (p : Fin n × Fin n) (r : List (Fin n × Fin n)) (y : M) :
    lword L (p :: r) y = L p.1 p.2 (lword L r y) := by sorry
