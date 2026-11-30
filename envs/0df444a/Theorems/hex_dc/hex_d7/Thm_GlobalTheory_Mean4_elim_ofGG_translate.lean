-- Prove2me | Theorems.hex_dc.hex_d7.Thm_GlobalTheory_Mean4_elim_ofGG_translate
-- name    : GlobalTheory.Mean4.elim_ofGG_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:28.965801+00:00
-- url     : https://prove2.me/theorems/dcd778d2-03c4-5dd9-bdbb-70c022015a27
-- title:
--   Mean4: elim of GG translate
-- statement:
--   The Mean4 construction uses the elim of GG translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaIndependentOfEmbedding.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaIndependentOfEmbedding.lean#L9-L24

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_df.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.elim_ofGG_translate (D : D7) (a b : ℝ) (τ : D.what₂.Tau) (g : D.R.GG) :
    (ofGG D (toGG D (Sum.inl τ) * g)).elim (fun _ => a) (fun _ => b) =
      (ofGG D g).elim (fun _ => a) (fun _ => b) := by sorry
