-- Prove2me | Theorems.hex_db.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_diff_fwd
-- name    : Formalism.MainNotions.BridgeLemma.diff_fwd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:27.108981+00:00
-- url     : https://prove2.me/theorems/dbfd4534-4c58-5bb8-92f8-ede3c89784a5
-- title:
--   Bridge Lemma: diff fwd
-- statement:
--   The Bridge Lemma construction uses the diff fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L149-L166

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H

theorem Formalism.MainNotions.BridgeLemma.diff_fwd (x : E) (hx : ∀ z : 𝓞 E, ∃ n : ℤ, Algebra.trace ℚ E (x * (z : E)) = n) (p : HeightOneSpectrum (𝓞 F)) :
    (A p).ιE x * algebraMap _ _ (δ p) ∈ (A p).O := by sorry
