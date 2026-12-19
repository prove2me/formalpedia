-- Prove2me | Theorems.hex_f5.hex_9c.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_exists_lift
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.A.exists_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:54:59.143263+00:00
-- url     : https://prove2.me/theorems/f59c057b-93ae-5638-8af8-fba34b6a9c76
-- title:
--   A: exists lift
-- statement:
--   The A construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L40-L57

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.A.exists_lift (n : G →* H) (hn : Continuous n) (ho : IsOpen (n.range : Set H)) (ψ : G →* ℂˣ)
    (hψ : Continuous ψ) (hk : n.ker ≤ ψ.ker) : ∃ χ : H →* ℂˣ, Continuous χ ∧ ∀ g, χ (n g) = ψ g := by sorry
