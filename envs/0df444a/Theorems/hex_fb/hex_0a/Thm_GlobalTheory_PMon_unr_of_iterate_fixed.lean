-- Prove2me | Theorems.hex_fb.hex_0a.Thm_GlobalTheory_PMon_unr_of_iterate_fixed
-- name    : GlobalTheory.PMon.unr_of_iterate_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:24:42.57348+00:00
-- url     : https://prove2.me/theorems/fb0a2eba-cd35-545d-8adb-79eb82cf5c6d
-- title:
--   PMon: unr of iterate fixed
-- statement:
--   The PMon construction uses the unr of iterate fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedOfFrobeniusIterateFixedFilZero.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedOfFrobeniusIterateFixedFilZero.lean#L10-L30

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemUnramifiedOfFrobeniusIterateFixedFil
import Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedExtFixedFieldFrobeniusPowDegreeStatement
import Definitions.hex_7e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.unr_of_iterate_fixed :
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (h : ℕ), 0 < h →
      ∀ c : P.R.B, P.φB^[h] c = c → (∀ j < h, ev P j c ∈ Fil P 0) →
        ∃ a : ↥(MaximalUnramifiedExtension l), fr l h a = a ∧ c = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B a := by sorry
