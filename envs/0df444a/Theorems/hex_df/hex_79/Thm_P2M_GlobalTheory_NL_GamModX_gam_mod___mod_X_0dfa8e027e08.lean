-- Prove2me | Theorems.hex_df.hex_79.Thm_P2M_GlobalTheory_NL_GamModX_gam_mod___mod_X_0dfa8e027e08
-- name    : P2M_GlobalTheory_NL_GamModX_gam_mod___mod_X_0dfa8e027e08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:50:54.220176+00:00
-- url     : https://prove2.me/theorems/df795549-5c00-5604-adcf-c3046b1c92e6
-- title:
--   P2 M Global Theory NL Gam Mod X gam mod   mod X 0dfa8e027e08: P2 M Global Theory NL Gam Mod X gam mod   mod X 0dfa8e027e08
-- statement:
--   The P2 M Global Theory NL Gam Mod X gam mod   mod X 0dfa8e027e08 construction uses the P2 M Global Theory NL Gam Mod X gam mod   mod X 0dfa8e027e08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmulOfDvdRepr.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmulOfDvdRepr.lean#L100-L112

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevelStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_18.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensityStatement
import Definitions.hex_1b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulOfDvdRepr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GamModX
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_NL_GamModX_gam_mod___mod_X_0dfa8e027e08 : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (_ : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL), let W := (HW l).W K s LL h;
    ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ →
      (∀ g : W.Gam, ∀ x ∈ W.N T, W.γD T g x ∈ W.N T) ∧
      (∀ g : W.Gam, ∀ x ∈ W.N T, ∃ y ∈ W.N T, W.γD T g x - x = (letπ : AA K LL) • y) ∧
      ∀ x ∈ W.N T, ∃ y ∈ W.N T, W.γD T W.gam x - x = W.X • y := by sorry

alias «GlobalTheory».«NL».«GamModX».«gam_mod_π_mod_X» := P2M_GlobalTheory_NL_GamModX_gam_mod___mod_X_0dfa8e027e08
