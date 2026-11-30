-- Prove2me | Theorems.hex_e4.hex_df.Thm_GlobalTheory_TwistChar_exists_char
-- name    : GlobalTheory.TwistChar.exists_char
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:47:30.322139+00:00
-- url     : https://prove2.me/theorems/e4df90a2-2c17-5216-8d5a-2084295f24b4
-- title:
--   Twist Char: exists char
-- statement:
--   The Twist Char construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTwistCharacterUnitsModSpecialIdeal.lean#L240-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsTwistCharacterUnitsModSpecialIdeal.lean#L240-L336

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TwistChar.exists_char (c : E ≃ₐ[F] E) (hc : ∀ x, c (c x) = x) (bar : 𝓞 E →+* 𝓞 E)
    (hbar : ∀ a, ((bar a : 𝓞 E) : E) = c a) (M p : ℕ) (hp : 0 < p) (hMp : p.Coprime M) (I : Ideal (𝓞 E))
    (hI : I * I.map bar = Ideal.span {(p : 𝓞 E)}) (hII : I ⊔ I.map bar = ⊤)
    (L : IntermediateField ℚ ℂ) (xi : (RA F E)ˣ →* ℂˣ)
    (tame : ∀ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 →
      (∃ w ∈ intHat F E, (x : RA F E) - 1 = (M * p) • w) → xi x = 1)
    (ram : ∃ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 ∧ (∃ w ∈ intHat F E, (x : RA F E) - 1 = M • w) ∧ xi x ≠ 1)
    (val : ∀ x : (RA F E)ˣ, (x : RA F E) * sg _ c x = 1 → ((xi x : ℂˣ) : ℂ) ∈ L) :
    ∃ χ : (𝓞 E ⧸ I)ˣ →* Lˣ, χ ≠ 1 ∧ ∀ (x : (RA F E)ˣ) (a : 𝓞 E) (u : (𝓞 E ⧸ I)ˣ),
      (x : RA F E) * sg _ c x = 1 → (∃ w ∈ intHat F E, (x : RA F E) - 1 = M • w) →
      (u : 𝓞 E ⧸ I) = Ideal.Quotient.mk I a →
      (x : RA F E) - 1 ⊗ₜ (a : E) ∈ hat1 F ((algebraMap (𝓞 E) E) '' (I : Set (𝓞 E))) →
      ((xi x : ℂˣ) : ℂ) = (((χ u : Lˣ) : L) : ℂ) := by sorry
