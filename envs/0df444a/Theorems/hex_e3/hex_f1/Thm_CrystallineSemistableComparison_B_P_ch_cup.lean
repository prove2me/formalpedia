-- Prove2me | Theorems.hex_e3.hex_f1.Thm_CrystallineSemistableComparison_B_P_ch_cup
-- name    : CrystallineSemistableComparison.B.P.ch_cup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T17:49:17.283973+00:00
-- url     : https://prove2.me/theorems/e3f15e0a-abb6-5830-b03d-66b0fdd7eaea
-- title:
--   P: ch cup
-- statement:
--   The P construction uses the ch cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/PropsC.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/PropsC.lean#L61-L62

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_52.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquarePull
import Definitions.hex_e2.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwAcrFromBase
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullFrob
import Definitions.hex_a1.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsPullbackEmptyProductOne
import Definitions.hex_33.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapFactor
import Definitions.hex_c4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCup
import Definitions.hex_46.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHClsEq
import Definitions.hex_df.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMorImg
import Definitions.hex_12.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulFil
import Definitions.hex_02.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCommutesGaloisAction
import Definitions.hex_c8.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiBaseLe
import Definitions.hex_fa.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcPullHc
import Definitions.hex_87.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcCup
import Definitions.hex_db.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedHcOneH
import Definitions.hex_0d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedCmp
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B

theorem CrystallineSemistableComparison.B.P.ch_cup : ∀ {l : ℕ} [Fact l.Prime], ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) {m n : ℕ} (h : n ≤ m) {i j s : ℕ} (e : i + j = s) (x : Hc F κ k m i) (y : Hc F κ k m j), redHc F κ k h s ((CH.mulP (OcA F κ k m)).cup e x y) = (CH.mulP (OcA F κ k n)).cup e (redHc F κ k h i x) (redHc F κ k h j y) := by sorry
