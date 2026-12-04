-- Prove2me | Theorems.hex_f8.hex_c4.Thm_CrystallineSemistableComparison_Pb_wK_rel
-- name    : CrystallineSemistableComparison.Pb.wK_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:08:57.009102+00:00
-- url     : https://prove2.me/theorems/f8c43189-d5f6-5b67-bacd-33ae31f15ffe
-- title:
--   Pb: w K rel
-- statement:
--   The Pb construction uses the w K rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/WchCover.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/WchCover.lean#L21-L23

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1Statement
import Definitions.hex_81.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPropertyPropagatesStatement
import Definitions.hex_e5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartUnionLeSiteStatement
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijectiveStatement
import Definitions.hex_e0.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFilStatement
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_WchCover
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_ConeSite_wK_rel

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.wK_rel : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {N m : ℕ}
    (i : X ⟶ PSpace K N) (y : Fin m → MvPolynomial (Fin (N + 1)) K) (s : ℕ) (k : Fin m) ⦃T T' : Thick (smFun X q)⦄,
    (T ⟶ T') → wK q i y s k T → (∃ β, wK q i y s β T') → wK q i y s k T' := by sorry
