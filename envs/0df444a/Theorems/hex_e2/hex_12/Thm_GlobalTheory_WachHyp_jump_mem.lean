-- Prove2me | Theorems.hex_e2.hex_12.Thm_GlobalTheory_WachHyp_jump_mem
-- name    : GlobalTheory.WachHyp.jump_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:20:18.17032+00:00
-- url     : https://prove2.me/theorems/e2127adc-4ea4-51d4-9f15-7dae79c070e9
-- title:
--   Wach Hyp: jump mem
-- statement:
--   The Wach Hyp construction uses the jump mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachHypothesisCrystallineLattices.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachHypothesisCrystallineLattices.lean#L11-L16

import Mathlib
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_ae.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachHypothesisCrystallineLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.WachHyp

theorem GlobalTheory.WachHyp.jump_mem (S : LocalSituation.Sit) (T : LocLat S.G S.Qp S.LL S.O) (τ : S.K →ₐ[S.Qp] S.LL) (a : ℤ)
    (h : IsJumpV S.PD T.ρ τ a) : a ∈ LocalSituation.Jset S T := by sorry
