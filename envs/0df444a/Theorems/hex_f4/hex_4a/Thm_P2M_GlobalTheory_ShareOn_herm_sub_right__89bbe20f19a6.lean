-- Prove2me | Theorems.hex_f4.hex_4a.Thm_P2M_GlobalTheory_ShareOn_herm_sub_right__89bbe20f19a6
-- name    : P2M_GlobalTheory_ShareOn_herm_sub_right__89bbe20f19a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:50:31.876559+00:00
-- url     : https://prove2.me/theorems/f44aae53-17e3-5205-a0ea-99a91916bd4d
-- title:
--   P2 M Global Theory Share On herm sub right  89bbe20f19a6: P2 M Global Theory Share On herm sub right  89bbe20f19a6
-- statement:
--   The P2 M Global Theory Share On herm sub right  89bbe20f19a6 construction uses the P2 M Global Theory Share On herm sub right  89bbe20f19a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniqueUpToTargetGroup.lean#L26-L28

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm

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
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.ShareOn
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_ShareOn_herm_sub_right__89bbe20f19a6 (G : Matrix (Fin r) (Fin r) E) (x y z : Fin r → E) :
    herm G x (y - z) = herm G x y - herm G x z := by sorry

alias «GlobalTheory».«ShareOn».«herm_sub_right'» := P2M_GlobalTheory_ShareOn_herm_sub_right__89bbe20f19a6
