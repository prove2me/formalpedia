-- Prove2me | Theorems.hex_dd.hex_e5.Thm_GlobalTheory_CompanionTheory_CupRep_near
-- name    : GlobalTheory.CompanionTheory.CupRep.near
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:08:40.665601+00:00
-- url     : https://prove2.me/theorems/dde5ca59-0646-5d83-8589-57108ec86d7c
-- title:
--   Cup Rep: near
-- statement:
--   The Cup Rep construction uses the near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L221-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L221-L296

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)

theorem GlobalTheory.CompanionTheory.CupRep.near (hF : IsFil Φ Fil) (hc : E.GrConst Fil) : ∀ (m : ℕ) (ℓ : Fin m → CH.Cn (CH.modF Φ.A) 1)
    (c : Fin m → Fin d → Φ.A.obj E.D) (h : Fin m → CH.Cn (CH.modF Φ.A) 0),
    (∀ k, h k ∈ FC (Fil ((1 : ℕ) : ℤ)) 0) →
    (∀ k, ℓ k - (∑ i, fc E σ ![i] (c k i) + CH.d (CH.modF Φ.A) 0 (h k)) ∈ FC (Fil ((1 + 1 : ℕ) : ℤ)) 1) →
    ∃ g, IsBd Fil m g ∧ cupListC Φ.A ℓ - ∑ I : Fin m → Fin d, fc E σ I (∏ k, c k (I k)) - g ∈
      FC (Fil ((m + 1 : ℕ) : ℤ)) m := by sorry
