-- Prove2me | Theorems.hex_eb.hex_c0.Thm_GlobalTheory_DefiniteMult_mem_adForms
-- name    : GlobalTheory.DefiniteMult.mem_adForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:32:07.536062+00:00
-- url     : https://prove2.me/theorems/ebc0fd7a-4d63-5f88-8240-dd9d5b8b75d1
-- title:
--   Definite Mult: mem ad Forms
-- statement:
--   The Definite Mult construction uses the mem ad Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDefiniteOfAllPlus.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDefiniteOfAllPlus.lean#L141-L150

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEqui
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteMult

theorem GlobalTheory.DefiniteMult.mem_adForms {G H W : Type} [Group G] [Group H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (p : G →* H)
    (Γ K : Subgroup G) (hK : ∀ q : p.range, ∃ κ ∈ K, p.rangeRestrict κ = q) (ρ : G →* Module.End ℂ W) (hρ : ∀ κ ∈ K, ρ κ = 1)
    (J : Subgroup p.range) (χ : J →* ℂˣ) (Ψ : G → W) (f : p.range → W) (hf : ∀ h, f (p.rangeRestrict h) = ρ h (Ψ h))
    (h : ∀ γ ∈ Γ, ∀ g, ∀ κ ∈ K, ∀ hκ : p.rangeRestrict κ ∈ J, Ψ (γ * g * κ) = (χ ⟨_, hκ⟩ : ℂ) • Ψ g) :
    f ∈ Bridge.AdForms (p.rangeRestrict.comp Γ.subtype) (ρ.comp Γ.subtype) J χ := by sorry
