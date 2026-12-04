-- Prove2me | Theorems.hex_f4.hex_af.Thm_GlobalTheory_CompanionTheory_ChartBijOf_glue_rings
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.glue_rings
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:18:53.482476+00:00
-- url     : https://prove2.me/theorems/f4afb018-93df-5be6-bc8d-79161e2382c1
-- title:
--   Chart Bij Of: glue rings
-- statement:
--   The Chart Bij Of construction uses the glue rings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L211-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L211-L262

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT

theorem GlobalTheory.CompanionTheory.ChartBijOf.glue_rings {K : Type} [CommRing K] {ι : Type} (A : Type) [CommRing A] [Algebra K A] (B : Finset ι → Type)
    [∀ S, CommRing (B S)] [∀ S, Algebra K (B S)] (ρ : ∀ {S T : Finset ι}, S ⊆ T → (B S →ₐ[K] B T))
    (ρ_id : ∀ (S : Finset ι) (h : S ⊆ S) y, ρ h y = y)
    (ρ_comp : ∀ {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) y, ρ h' (ρ h y) = ρ (h.trans h') y)
    (τ : ∀ S : Finset ι, S.Nonempty → (A →ₐ[K] B S))
    (hτ : ∀ {S T : Finset ι} (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) x, ρ h (τ S hS x) = τ T hT x) :
    ∃ (R : Finset ι → CommAlgCat.{0} K) (res : ∀ {S T : Finset ι}, S ⊆ T → (R S →ₐ[K] R T)) (base : R ∅ ≃ₐ[K] A)
      (b : ∀ S : Finset ι, S.Nonempty → (R S ≃ₐ[K] B S)),
      (∀ (S : Finset ι) (h : S ⊆ S) y, res h y = y) ∧
      (∀ {S T U : Finset ι} (h : S ⊆ T) (h' : T ⊆ U) y, res h' (res h y) = res (h.trans h') y) ∧
      (∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) y, b T hT (res h y) = ρ h (b S hS y)) ∧
      (∀ (T : Finset ι) (hT : T.Nonempty) g, b T hT (res (Finset.empty_subset T) (base.symm g)) = τ T hT g) := by sorry
