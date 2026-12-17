-- Prove2me | Theorems.hex_fd.hex_af.Thm_GlobalTheory_DetHT_Covol_norm_det_col_le
-- name    : GlobalTheory.DetHT.Covol.norm_det_col_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:56:07.352213+00:00
-- url     : https://prove2.me/theorems/fdaf9aa3-de20-5d1d-9086-38a3c3c0941c
-- title:
--   Covol: norm det col le
-- statement:
--   The Covol construction uses the norm det col le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeStatement.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeStatement.lean#L20-L33

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.DetHT
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.Covol
open Matrix GlobalTheory.LineNorm

theorem GlobalTheory.DetHT.Covol.norm_det_col_le {C : Type} [NormedField C] {m : ℕ} (g : Matrix (Fin m) (Fin m) C) (σ : Fin m → Fin m) :
    ‖(g.submatrix id σ).det‖ ≤ ‖g.det‖ := by sorry
