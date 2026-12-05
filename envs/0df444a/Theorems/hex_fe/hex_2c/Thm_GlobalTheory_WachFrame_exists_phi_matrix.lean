-- Prove2me | Theorems.hex_fe.hex_2c.Thm_GlobalTheory_WachFrame_exists_phi_matrix
-- name    : GlobalTheory.WachFrame.exists_phi_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:05:22.144364+00:00
-- url     : https://prove2.me/theorems/fe2cdcf6-a68d-548d-b522-1224c70ba936
-- title:
--   Wach Frame: exists phi matrix
-- statement:
--   The Wach Frame construction uses the exists phi matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantWachModuleBasisOfNonnegJumps.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantWachModuleBasisOfNonnegJumps.lean#L67-L81

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_fc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsOverLettersOfCrysWith
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Definitions.hex_9b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComparisonHolds
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeightsFromJumpsIff
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_66.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachFrame
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) {T : LocLat G Qp LL O} {n : ℕ}
variable (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O]

theorem GlobalTheory.WachFrame.exists_phi_matrix (hI : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) → ∃ y, inc l O y = a)
    (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T)
    (hφ : ∀ x ∈ W.N T, W.φD T x ∈ W.N T) :
    ∃ Pm : ZMod f → Matrix (Fin n) (Fin n) O⟦X⟧, ∀ k, W.φD T (b k : W.DD T) =
      ∑ m, (fun i => inc l O (Pm i m k) : LetA O f) • (b m : W.DD T) := by sorry
