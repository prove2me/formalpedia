-- Prove2me | Theorems.hex_e7.hex_73.Thm_Formalism_L2_G_RelativeIndexFlags_frlat_re
-- name    : Formalism.L2.G.RelativeIndexFlags.frlat_re
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:11.277383+00:00
-- url     : https://prove2.me/theorems/e773b6f4-09ab-5b93-97d6-3c14006f6e80
-- title:
--   Relative Index Flags: frlat re
-- statement:
--   The Relative Index Flags construction uses the frlat re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/SelfDualCongr.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/SelfDualCongr.lean#L109-L129

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
variable {p : ℕ} {G : GAtP p}

theorem Formalism.L2.G.RelativeIndexFlags.frlat_re {k : ℕ} (hk : k = n) (v : HeightOneSpectrum (𝓞 F))
    (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
    (Lb0 : Submodule (𝓞 E) (Fin k → E)) (B0 : GL (Fin k) E) (fr : GL (Fin k) (v.adicCompletion F))
    (hfr : fr = bc (piE v φ) B0)
    (h : ∀ t : Fin k → v.adicCompletion F, (∃ x ∈ Formalism.L2.Herm.locL v Lb0, ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, ((fr⁻¹ : GL (Fin k) (v.adicCompletion F)) :
        Matrix (Fin k) (Fin k) (v.adicCompletion F)).mulVec t a ∈ v.adicCompletionIntegers F)
    (Lb' : Submodule (𝓞 E) (Fin n → E)) (hLb : Lb' = reL hk Lb0) :
    ∀ t : Fin n → v.adicCompletion F, (∃ x ∈ Formalism.L2.Herm.locL v Lb', ∀ a, (φ (x a)).1 = t a) ↔
      ∀ a, (((bc (piE v φ) (reGL hk E B0))⁻¹ : GL (Fin n) (v.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (v.adicCompletion F)).mulVec t a ∈ v.adicCompletionIntegers F := by sorry
