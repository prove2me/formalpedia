-- Prove2me | Theorems.hex_ff.hex_80.Thm_GlobalTheory_RatCount_exists_den_of_isCompact_tensor
-- name    : GlobalTheory.RatCount.exists_den_of_isCompact_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:03.679021+00:00
-- url     : https://prove2.me/theorems/ff8074d0-d53f-5023-9248-7c6a1f722006
-- title:
--   Rat Count: exists den of is Compact tensor
-- statement:
--   The Rat Count construction uses the exists den of is Compact tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NcardRationalPointsTranslatedCompactLePow.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NcardRationalPointsTranslatedCompactLePow.lean#L66-L88

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_bf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatCount

theorem GlobalTheory.RatCount.exists_den_of_isCompact_tensor {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {K : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)} (hK : IsCompact K) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : E, (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) ⊗ₜ[F] a ∈ K → IsIntegral ℤ ((m : E) * a) := by sorry
