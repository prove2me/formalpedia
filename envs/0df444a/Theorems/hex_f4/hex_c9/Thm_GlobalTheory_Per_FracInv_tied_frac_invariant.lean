-- Prove2me | Theorems.hex_f4.hex_c9.Thm_GlobalTheory_Per_FracInv_tied_frac_invariant
-- name    : GlobalTheory.Per.FracInv.tied_frac_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:30:35.065295+00:00
-- url     : https://prove2.me/theorems/f4c92b20-0329-50ae-b185-24b666b7c677
-- title:
--   Frac Inv: tied frac invariant
-- statement:
--   The Frac Inv construction uses the tied frac invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatioInvariantInK0.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RatioInvariantInK0.lean#L11-L30

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_b4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfInvariant
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemMaxUnramifiedOfCrystallineRatio
import Definitions.hex_dc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioInvariantInK0
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FracInv

theorem GlobalTheory.Per.FracInv.tied_frac_invariant : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI →
    ∀ (K : FinExt l) (a b : P.R.B), b ≠ 0 → (∀ g ∈ GK K, P.actQ g a * b = a * P.actQ g b) →
      ∃ c : ↥(K0 K), a = algebraMap ↥(K0 K) P.R.B c * b := by sorry
