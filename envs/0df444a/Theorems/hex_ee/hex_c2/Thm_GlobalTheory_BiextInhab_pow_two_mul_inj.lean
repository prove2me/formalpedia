-- Prove2me | Theorems.hex_ee.hex_c2.Thm_GlobalTheory_BiextInhab_pow_two_mul_inj
-- name    : GlobalTheory.BiextInhab.pow_two_mul_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:44.69145+00:00
-- url     : https://prove2.me/theorems/eec293f5-5575-5ccc-a514-90451a7eb0ab
-- title:
--   Biext Inhab: pow two mul inj
-- statement:
--   The Biext Inhab construction uses the pow two mul inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPowDivFactorialLe.lean#L21-L23

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
variable {K : Type} [Field K] {l d : ℕ}

theorem GlobalTheory.BiextInhab.pow_two_mul_inj (hl : l.Prime) {a b : ℕ} (h : l ^ (2 * a) = l ^ (2 * b)) : a = b := by sorry
