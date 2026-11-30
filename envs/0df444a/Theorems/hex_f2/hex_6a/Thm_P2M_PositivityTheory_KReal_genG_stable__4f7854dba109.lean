-- Prove2me | Theorems.hex_f2.hex_6a.Thm_P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
-- name    : P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:03:02.131307+00:00
-- url     : https://prove2.me/theorems/f26a3590-8ff1-4374-9a00-2e623edb289b
-- title:
--   P2 M Positivity Theory KReal gen G stable  4f7854dba109: P2 M Positivity Theory KReal gen G stable  4f7854dba109
-- statement:
--   The P2 M Positivity Theory KReal gen G stable  4f7854dba109 construction uses the P2 M Positivity Theory KReal gen G stable  4f7854dba109 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreMain.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/CoreMain.lean#L99-L104

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem P2M_PositivityTheory_KReal_genG_stable__4f7854dba109 (act : Mat r s →ₗ[ℂ] Module.End ℂ M) (S : Submodule ℂ M) :
    ∀ W, ∀ x ∈ genG act S, act W x ∈ genG act S := by sorry

alias «PositivityTheory».«KReal».«genG_stable'» := P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
