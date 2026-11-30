-- Prove2me | Theorems.hex_e6.hex_37.Thm_Formalism_MainNotions_N_irredOn_fbCast
-- name    : Formalism.MainNotions.N.irredOn_fbCast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:12:11.766659+00:00
-- url     : https://prove2.me/theorems/e637b1da-7fdc-4dc0-80a3-a0289ff3a98a
-- title:
--   N: irred On fb Cast
-- statement:
--   The N construction uses the irred On fb Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/IrreducibilityOfTheoremThree.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/IrreducibilityOfTheoremThree.lean#L52-L61

import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.irredOn_fbCast {Γ : Type} [Group Γ] {p q : ℕ} (h : p = q) (hp : p.Prime) (hq : q.Prime) {a : ℕ}
    (ρ : Γ →* GL (Fin a) (Fb p hp))
    (hρ : @Formalism.CyclotomicNorms.IrredOn a p ⟨hp⟩ Γ _ ρ ⊤) :
    @Formalism.CyclotomicNorms.IrredOn a q ⟨hq⟩ Γ _ (mapRep (fbCast h hp hq).toRingHom ρ) ⊤ := by sorry
