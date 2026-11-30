-- Prove2me | Theorems.hex_de.hex_52.Thm_GlobalTheory_CompanionTheory_TwFil_acrisZero_map_algebraMap
-- name    : GlobalTheory.CompanionTheory.TwFil.acrisZero_map_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:31.153383+00:00
-- url     : https://prove2.me/theorems/de52664c-4579-52b6-b426-488ddaab5773
-- title:
--   Tw Fil: acris Zero map algebra Map
-- statement:
--   The Tw Fil construction uses the acris Zero map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistFrobeniusFiltrationCompat.lean#L131-L133

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwFil
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.TwFil.acrisZero_map_algebraMap {A B : PAlg l} {f : A.A →+* B.A} (h : PdOk f) (x : A.W) :
    h.acr0 (algebraMap A.W A.Acr0 x) = algebraMap B.W B.Acr0 (WittVector.map f x) := by sorry
