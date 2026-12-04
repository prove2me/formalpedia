-- Prove2me | Theorems.hex_df.hex_63.Thm_GlobalTheory_HeckeStdBase_mem_range_of_roots
-- name    : GlobalTheory.HeckeStdBase.mem_range_of_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:23:46.934297+00:00
-- url     : https://prove2.me/theorems/df63ee8a-8456-5bb9-968d-b118a0e1bc3d
-- title:
--   Hecke Std Base: mem range of roots
-- statement:
--   The Hecke Std Base construction uses the mem range of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L45-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L45-L112

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeStdBase

theorem GlobalTheory.HeckeStdBase.mem_range_of_roots {K : Type} [Field K] {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    {l : ℕ} (hl : l.Prime) (hu : ∀ d : ℕ, ¬ l ∣ d → IsUnit (d : O))
    (φ : K →+* ℂ) (ψ : K →+* FractionRing O) (p : K[X]) (hp : p.Monic)
    (hr : ∀ ρ : ℂ, (p.map φ).IsRoot ρ → ∃ d : ℕ, ¬ l ∣ d ∧ IsIntegral ℤ ((d : ℂ) * ρ))
    (μ : FractionRing O) (hμ : (p.map ψ).IsRoot μ) : μ ∈ (algebraMap O (FractionRing O)).range := by sorry
