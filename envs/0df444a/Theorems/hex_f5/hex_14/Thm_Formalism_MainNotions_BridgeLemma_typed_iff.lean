-- Prove2me | Theorems.hex_f5.hex_14.Thm_Formalism_MainNotions_BridgeLemma_typed_iff
-- name    : Formalism.MainNotions.BridgeLemma.typed_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:03:34.621851+00:00
-- url     : https://prove2.me/theorems/f51444a1-d939-5f86-bab2-3b0454f22f06
-- title:
--   Bridge Lemma: typed iff
-- statement:
--   The Bridge Lemma construction uses the typed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L467-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L467-L530

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Polynomial
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
variable {ell : ℕ} (sg : SplitAt A.Fp A.Ep A.cj ell)

theorem Formalism.MainNotions.BridgeLemma.typed_iff (s : ℕ) (X : A.Ep) :
    sg.e (sg.e.symm ((sg.e X).1, (-1) ^ s * (sg.e X).2) * algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹)) ∈
        Formalism.FourierDecayAlt.I.orderR (𝒪[A.Fp]) (sg.q : A.Fp) ↔
      algebraMap A.Fp A.Ep ((sg.q : A.Fp)⁻¹) * X ∈ A.O ∧
        algebraMap A.Fp A.Ep (((sg.q : A.Fp) ^ 2)⁻¹) * (X - (-1) ^ s * A.cj X) ∈ A.O := by sorry
