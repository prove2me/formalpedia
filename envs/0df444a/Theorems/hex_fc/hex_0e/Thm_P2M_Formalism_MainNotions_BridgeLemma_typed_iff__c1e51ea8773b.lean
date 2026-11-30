-- Prove2me | Theorems.hex_fc.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma_typed_iff__c1e51ea8773b
-- name    : P2M_Formalism_MainNotions_BridgeLemma_typed_iff__c1e51ea8773b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:08.855588+00:00
-- url     : https://prove2.me/theorems/fc0eb721-e1b1-522a-b865-9e6949225af1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma typed iff  c1e51ea8773b: P2 M Formalism Main Notions Bridge Lemma typed iff  c1e51ea8773b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma typed iff  c1e51ea8773b construction uses the P2 M Formalism Main Notions Bridge Lemma typed iff  c1e51ea8773b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L531-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L531-L567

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
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
variable {ell : ℕ} (sg : SplitAt A.Fp A.Ep A.cj ell)

theorem P2M_Formalism_MainNotions_BridgeLemma_typed_iff__c1e51ea8773b (s : ℕ) (X : A.Ep) :
    sg.e (sg.e.symm ((sg.e X).1, (-1) ^ s * (sg.e X).2) * algebraMap A.Fp A.Ep (sg.q : A.Fp)) ∈
        Formalism.FourierDecayAlt.I.orderR (𝒪[A.Fp]) (sg.q : A.Fp) ↔
      algebraMap A.Fp A.Ep (sg.q : A.Fp) * X ∈ A.O ∧ (X - (-1) ^ s * A.cj X) ∈ A.O := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«typed_iff'» := P2M_Formalism_MainNotions_BridgeLemma_typed_iff__c1e51ea8773b
