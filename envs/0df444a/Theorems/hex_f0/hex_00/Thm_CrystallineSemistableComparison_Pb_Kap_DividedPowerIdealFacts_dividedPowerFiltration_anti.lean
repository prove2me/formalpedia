-- Prove2me | Theorems.hex_f0.hex_00.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerIdealFacts_dividedPowerFiltration_anti
-- name    : CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dividedPowerFiltration_anti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:34:56.451289+00:00
-- url     : https://prove2.me/theorems/f000e6cd-3cea-5502-895b-c25a9549c477
-- title:
--   Divided Power Ideal Facts: divided Power Filtration anti
-- statement:
--   The Divided Power Ideal Facts construction uses the divided Power Filtration anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/ValuationChainProofs/CgBasis.lean#L18-L21

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_61.hex_6a.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_anti
import Theorems.hex_d1.hex_f1.Thm_GlobalTheory_CompanionTheory_ChartFil_dividedPowerFiltration_anti
import Theorems.hex_4f.hex_99.Thm_GlobalTheory_CompanionTheory_LatticeFinite_dividedPowerFiltration_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts
variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

theorem CrystallineSemistableComparison.Pb.Kap.DividedPowerIdealFacts.dividedPowerFiltration_anti (γ : DividedPowers I) {r r' : ℕ} (h : r ≤ r') : pdP γ r' ≤ pdP γ r := by sorry
