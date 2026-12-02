-- Prove2me | Theorems.hex_f7.hex_81.Thm_CompanionTheory_SWFin_HFin_eq
-- name    : CompanionTheory.SWFin.HFin_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:13.081737+00:00
-- url     : https://prove2.me/theorems/f781be85-1239-57a2-bbd5-82c03368a64a
-- title:
--   SWFin: HFin eq
-- statement:
--   The SWFin construction uses the HFin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L35-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L35-L60

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem CompanionTheory.SWFin.HFin_eq {M : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    (HFin 𝔸[F] (conj F E).toAlgHom J).subgroupOf (unitaryPoints F E J 𝔸[F]) = (unitaryDiagonal F J).range := by sorry
