-- Prove2me | Theorems.hex_e0.hex_d9.Thm_GlobalTheory_SgInf_LocEmb_isCompact_quotSet
-- name    : GlobalTheory.SgInf.LocEmb.isCompact_quotSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:17.375481+00:00
-- url     : https://prove2.me/theorems/e0d9c207-9a4a-56f4-b720-df873a849771
-- title:
--   Loc Emb: is Compact quot Set
-- statement:
--   The Loc Emb construction uses the is Compact quot Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralCompactLeQuotientMeasureBessel.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralCompactLeQuotientMeasureBessel.lean#L49-L56

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_0d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralCompactLeQuotientMeasureBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.LocEmb
variable {k r : ℕ}

theorem GlobalTheory.SgInf.LocEmb.isCompact_quotSet {K : Set (Mt k r)} (hK : IsCompact K)
    (hd : ∀ x ∈ K, (Matrix.of x : Mat k r).det ≠ 0) : IsCompact (quotSet K) := by sorry
