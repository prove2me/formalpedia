-- Prove2me | Theorems.hex_f8.hex_03.Thm_GlobalTheory_GO_ChSrc_Tied_chainTh_Kmap_ev
-- name    : GlobalTheory.GO.ChSrc.Tied.chainTh_Kmap_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:45.952478+00:00
-- url     : https://prove2.me/theorems/f8033786-5379-5633-bf74-84fc5d3e4adf
-- title:
--   Tied: chain Th Kmap ev
-- statement:
--   The Tied construction uses the chain Th Kmap ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L740-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L740-L742

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
variable {A} {hc : X.Tau → HCParam R} (h : A.Tied hc) {cD : X.Tau → ℂ} {Th : A.ThFam} (hJ : A.JetTie σ hc (A.jetTh cD Th))
include h hJ

theorem GlobalTheory.GO.ChSrc.Tied.chainTh_Kmap_ev (i : ℕ) (hi : i < R.m) (c : (A.F i).Cl) (c' : (A.F (i + 1)).Cl) (x : (A.F i).V) :
    (A.chainTh σ hc cD Th).Kmap i c c' (A.ev σ i x) = A.ev σ (i + 1) (A.ker i c c' x) := by sorry
