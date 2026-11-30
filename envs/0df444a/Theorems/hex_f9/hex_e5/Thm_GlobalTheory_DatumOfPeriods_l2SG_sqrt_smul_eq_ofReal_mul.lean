-- Prove2me | Theorems.hex_f9.hex_e5.Thm_GlobalTheory_DatumOfPeriods_l2SG_sqrt_smul_eq_ofReal_mul
-- name    : GlobalTheory.DatumOfPeriods.l2SG_sqrt_smul_eq_ofReal_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:30:13.293044+00:00
-- url     : https://prove2.me/theorems/f9e56784-e5fe-55ee-807e-4a377c1148e8
-- title:
--   Datum Of Periods: l2 SG sqrt smul eq of Real mul
-- statement:
--   The Datum Of Periods construction uses the l2 SG sqrt smul eq of Real mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMapPairingBound.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMapPairingBound.lean#L43-L56

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_72.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KStableFiniteDimSmoothCompactRootStable
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DatumOfPeriods
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.DatumOfPeriods.l2SG_sqrt_smul_eq_ofReal_mul {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] (ν : Measure (Formalism.QuantumDeterminants.Mt k r))
    (F : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → Wp) (n : ℕ) (c : ℝ)
    (h : l2SG ν F = ENNReal.ofReal c) :
    l2SG ν (fun g => ((Real.sqrt n : ℝ) : ℂ) • F g) = ENNReal.ofReal (c * n) := by sorry
