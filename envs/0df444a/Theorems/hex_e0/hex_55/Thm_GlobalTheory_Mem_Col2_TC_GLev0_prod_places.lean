-- Prove2me | Theorems.hex_e0.hex_55.Thm_GlobalTheory_Mem_Col2_TC_GLev0_prod_places
-- name    : GlobalTheory.Mem.Col2.TC.GLev0.prod_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:15.907203+00:00
-- url     : https://prove2.me/theorems/e055d793-97d3-5e4d-94fc-f723ffac7947
-- title:
--   GLev0: prod places
-- statement:
--   The GLev0 construction uses the prod places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L408-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelTwistPrimesStepZeroCharacterEqOne.lean#L408-L441

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)

theorem GlobalTheory.Mem.Col2.TC.GLev0.prod_places (Φ : (B.primes X).vGs → ℂ)
    (f : ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 B.host.F)), (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal → ℂ)
    (hf : ∀ i v h, ∃ (w : HeightOneSpectrum (𝓞 B.host.E)) (hw : w ∈ (B.primes X).vG i), w.under (𝓞 B.host.F) = v ∧
      f i v h = Φ ⟨w, mem_vGs.2 ⟨i, hw⟩⟩) :
    ∏ w, Φ w = ∏ i : Fin 2, ∏ᶠ (v : HeightOneSpectrum (𝓞 B.host.F)) (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal), f i v h := by sorry
