-- Prove2me | Theorems.hex_ef.hex_da.Thm_MainStatements_WeightKernel_PArchZero_tensor_update
-- name    : MainStatements.WeightKernel.PArchZero.tensor_update
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:15:14.253843+00:00
-- url     : https://prove2.me/theorems/efda2fb8-66a0-5f18-8e8e-94cb8cb729cd
-- title:
--   PArch Zero: tensor update
-- statement:
--   The PArch Zero construction uses the tensor update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchZero.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchZero.lean#L77-L83

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_0b.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchZero
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchZero
variable {D : D7} {V : HSp D}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
open Classical

theorem MainStatements.WeightKernel.PArchZero.tensor_update (fa : ∀ w, GArch σ J w → ℂ) (ff : ∀ v, GLoc σ J v → ℂ) (w : InfinitePlace F)
    (φ : GArch σ J w → ℂ) :
    tensor σ J (Function.update fa w φ) ff = fun g => rest fa ff w g * φ (projArch σ J w g) := by sorry
