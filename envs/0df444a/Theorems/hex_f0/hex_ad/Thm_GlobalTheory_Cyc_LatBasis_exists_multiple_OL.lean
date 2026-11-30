-- Prove2me | Theorems.hex_f0.hex_ad.Thm_GlobalTheory_Cyc_LatBasis_exists_multiple_OL
-- name    : GlobalTheory.Cyc.LatBasis.exists_multiple_OL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:02:01.21094+00:00
-- url     : https://prove2.me/theorems/f0ad20de-09b5-5bf8-95f6-77165ebaa7f7
-- title:
--   Lat Basis: exists multiple OL
-- statement:
--   The Lat Basis construction uses the exists multiple OL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicBasisGaloisLatticeSameMatrices.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicBasisGaloisLatticeSameMatrices.lean#L107-L114

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicBasisGaloisLatticeSameMatrices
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.LatBasis

theorem GlobalTheory.Cyc.LatBasis.exists_multiple_OL {l : ℕ} [Fact l.Prime] (LL : FinExt l) (a : ↥LL.1) :
    ∃ c : ℤ_[l], c ≠ 0 ∧ ∃ o : ↥(OL LL),
      algebraMap ↥(OL LL) ↥LL.1 o = algebraMap ℤ_[l] ℚ_[l] c • a := by sorry
