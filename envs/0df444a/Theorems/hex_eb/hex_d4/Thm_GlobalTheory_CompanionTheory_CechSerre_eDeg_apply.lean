-- Prove2me | Theorems.hex_eb.hex_d4.Thm_GlobalTheory_CompanionTheory_CechSerre_eDeg_apply
-- name    : GlobalTheory.CompanionTheory.CechSerre.eDeg_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:48:00.673469+00:00
-- url     : https://prove2.me/theorems/ebd42943-3f95-5e47-99b1-63704c436279
-- title:
--   Cech Serre: e Deg apply
-- statement:
--   The Cech Serre construction uses the e Deg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechHodgeToCohomologyIso.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechHodgeToCohomologyIso.lean#L99-L102

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_8c.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDoubleComplexMapStatement
import Definitions.hex_fd.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexDegenerateColumnIsoStatement
import Definitions.hex_27.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexLeadSurjectiveStatement
import Definitions.hex_55.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleComplexMapLeadCompatStatement
import Definitions.hex_4c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeToCohomologyIso
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
variable {C : Type 1} [Category.{0} C]
variable {ι : Type}

theorem GlobalTheory.CompanionTheory.CechSerre.eDeg_apply (F : C ⥤ ModuleCat.{0} R) (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α))
    (hc : ∀ T, ∃ α, U α T) (a : ℕ)
    (hv : ∀ n (i : Fin (n + 1) → ι) r, r ≠ a → Subsingleton (HU F (capT U i) r)) (j : ℕ) (x : CH.H F (a + j)) :
    eDeg F U hU hc a hv j x = eCol F U hU a j (eRow F U hU a hv j (eTot F U hU hc (a + j) x)) := by sorry
