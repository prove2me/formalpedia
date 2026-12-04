-- Prove2me | Theorems.hex_e0.hex_01.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_tw
-- name    : PositivityTheory.Rg.BcB.F.U.UU.pu_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:23:24.556279+00:00
-- url     : https://prove2.me/theorems/e001e4d1-bfca-5585-b0b3-7e05d82c50fc
-- title:
--   UU: pu tw
-- statement:
--   The UU construction uses the pu tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/SphericalHeckeUnitary/PuSphHecke.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/SphericalHeckeUnitary/PuSphHecke.lean#L122-L129

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U PositivityTheory.Rg.BcB.F.U.UU
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)}
  {F : UFam S lam K'} {B : Finset (Pl E)}

theorem PositivityTheory.Rg.BcB.F.U.UU.pu_tw (h1 : SphOne) (hC : CompUnit) (hS : SphStarU) (hE : GlobalTheory.BCT.Unr E) (hB : LevelOff S B K') (i : F.ι)
    (w : Pl E) (hw : w ∈ S) (hwB : w ∉ B) (h₁ h₂ : UL n w → ℂ) (hh₁ : IsHecke (KL n w) h₁) (hh₂ : IsHecke (KL n w) h₂) :
    twTr (F.σ i w).ρ (KL n w) (KL n w) (lconv h₁ h₂) LinearMap.id =
      twTr (F.σ i w).ρ (KL n w) (KL n w) h₁ LinearMap.id * twTr (F.σ i w).ρ (KL n w) (KL n w) h₂ LinearMap.id ∧
    twTr (F.σ i w).ρ (KL n w) (KL n w) ((KL n w : Set (UL n w)).indicator 1) LinearMap.id = 1 := by sorry
