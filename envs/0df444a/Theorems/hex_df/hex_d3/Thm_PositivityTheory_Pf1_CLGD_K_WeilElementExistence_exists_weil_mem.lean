-- Prove2me | Theorems.hex_df.hex_d3.Thm_PositivityTheory_Pf1_CLGD_K_WeilElementExistence_exists_weil_mem
-- name    : PositivityTheory.Pf1.CLGD.K.WeilElementExistence.exists_weil_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:38.484098+00:00
-- url     : https://prove2.me/theorems/dfd31bc5-e358-56bb-b703-aea192fe380c
-- title:
--   Weil Element Existence: exists weil mem
-- statement:
--   The Weil Element Existence construction uses the exists weil mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/WeilElementExists.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/WeilElementExists.lean#L18-L45

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_33.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHcharPrescribedTrivial
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_82.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilElementExists
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.PRep GlobalTheory.SmGL
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.WeilElementExistence
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem PositivityTheory.Pf1.CLGD.K.WeilElementExistence.exists_weil_mem {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 F)} (h : IsPlaceOver A w)
    (S : Set (Dec (F := F) A)) (hS : IsOpen S) (d : Dec (F := F) A) (hd : d ∈ S) :
    ∃ τ : Weil h, (⟨τ.1, Weil_le_Dec h τ.2⟩ : Dec (F := F) A) ∈ S := by sorry
