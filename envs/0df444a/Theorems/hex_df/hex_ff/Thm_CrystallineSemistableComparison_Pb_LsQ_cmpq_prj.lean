-- Prove2me | Theorems.hex_df.hex_ff.Thm_CrystallineSemistableComparison_Pb_LsQ_cmpq_prj
-- name    : CrystallineSemistableComparison.Pb.LsQ.cmpq_prj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:19:09.865289+00:00
-- url     : https://prove2.me/theorems/dfff36c8-92e9-5979-9596-fcfbf5bb5a31
-- title:
--   Ls Q: cmpq prj
-- statement:
--   The Ls Q construction uses the cmpq prj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/QuoZeroSub.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/QuoZeroSub.lean#L115-L120

import Mathlib
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Definitions.hex_df.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompareQuotientBijectiveStatement
import Definitions.hex_d3.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijCov
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTransStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k}
variable {n : ℕ} (hn : n ≠ 0)

theorem CrystallineSemistableComparison.Pb.LsQ.cmpq_prj (j : ℕ) (z : (Kt l F ρ (n + 1)).H j) :
    (cmpq (sW l F ρ (n + 1)).A l n).mapH j ((prj l (Kt l F ρ (n + 1)) n).mapH j z) =
      (qM (sW l F ρ (n + 1)).A l n).pull j z := by sorry
