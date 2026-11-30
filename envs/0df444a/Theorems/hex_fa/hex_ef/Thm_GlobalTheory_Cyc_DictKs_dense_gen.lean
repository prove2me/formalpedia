-- Prove2me | Theorems.hex_fa.hex_ef.Thm_GlobalTheory_Cyc_DictKs_dense_gen
-- name    : GlobalTheory.Cyc.DictKs.dense_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:26:41.137451+00:00
-- url     : https://prove2.me/theorems/faef6855-f4ac-55d2-a0a3-189f496b5838
-- title:
--   Dict Ks: dense gen
-- statement:
--   The Dict Ks construction uses the dense gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocLatV.lean#L219-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/T2SpaceLocLatV.lean#L219-L271

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.DictKs
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.DictKs.dense_gen (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) (hs : W.s = s)
    (M : Submonoid ↥W.GKs) (hM : IsClosed (M : Set ↥W.GKs))
    (h1 : ∀ g : ↥W.GKs, W.resΓ (g : ↥(GK K)) = 1 → g ∈ M)
    (h2 : ∀ g : ↥W.GKs, W.resΓ (g : ↥(GK K)) = W.gam → g ∈ M) (g : ↥W.GKs) : g ∈ M := by sorry
