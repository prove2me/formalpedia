-- Prove2me | Theorems.hex_e6.hex_c6.Thm_GlobalTheory_ThetaCoset_thetaSum_coset
-- name    : GlobalTheory.ThetaCoset.thetaSum_coset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:04:46.631226+00:00
-- url     : https://prove2.me/theorems/e6c6c02e-4d4e-57ad-b05c-53b2f7cbff12
-- title:
--   Theta Coset: theta Sum coset
-- statement:
--   The Theta Coset construction uses the theta Sum coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumCosetLattice.lean#L48-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumCosetLattice.lean#L48-L114

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_5d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumCosetLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.ThetaCoset
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaCoset.thetaSum_coset (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F) (ha : a ≠ 0)
    (r : κ → FiniteAdeleRing (𝓞 F) F) (ρ : κ → F) (hρ : ratFin F κ ρ - r ∈ scaledInt F κ a)
    (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ) :
    thetaSum F (pureA F f (Set.indicator {y | y - r ∈ scaledInt F κ a} fun _ => (1 : ℂ))) =
      ∑' l : boxLat F κ a, f (ratInf F κ ρ + l) := by sorry
