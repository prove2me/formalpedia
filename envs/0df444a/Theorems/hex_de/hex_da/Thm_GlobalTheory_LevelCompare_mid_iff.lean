-- Prove2me | Theorems.hex_de.hex_da.Thm_GlobalTheory_LevelCompare_mid_iff
-- name    : GlobalTheory.LevelCompare.mid_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:30.120303+00:00
-- url     : https://prove2.me/theorems/dedad183-905a-5988-b31a-5aa12536db67
-- title:
--   Level Compare: mid iff
-- statement:
--   The Level Compare construction uses the mid iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeAtLevelsIffUpToLevel.lean#L750-L762
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeAtLevelsIffUpToLevel.lean#L750-L762

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) {K : FinExt l} {s : ℕ}
  {LL : FinExt l} (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
  (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
set_option maxHeartbeats 1000000

theorem GlobalTheory.LevelCompare.mid_iff (ht : LocTied l P AI) (hT : IsCrys (P.PD K) T.ρ) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (hpt : GlobalTheory.NL.Pt H h i ζ τ) : SpanAt (H.W K s LL h) T i ζ τ ↔ CoeffAt (H.W K s LL h) T i ζ τ := by sorry
