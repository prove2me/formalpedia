-- Prove2me | Theorems.hex_f4.hex_c2.Thm_GlobalTheory_LatGlue_eq_zero_of_sum_smul_piMap
-- name    : GlobalTheory.LatGlue.eq_zero_of_sum_smul_piMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:36:01.807903+00:00
-- url     : https://prove2.me/theorems/f4c2758b-3f3e-5272-a231-ba3049581c36
-- title:
--   Lat Glue: eq zero of sum smul pi Map
-- statement:
--   The Lat Glue construction uses the eq zero of sum smul pi Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentSubmodulesGlueFinite.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentSubmodulesGlueFinite.lean#L34-L43

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmoduleSectionsAffineStatement
import Definitions.hex_81.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLatticeLocalBasisStatement
import Definitions.hex_ed.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentSubmodulesGlueFinite
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory.QCoh GlobalTheory.PerfdLat GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory.LB (resG_resG)
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.eq_zero_of_sum_smul_piMap {R S : Type} [CommRing R] [CommRing S] [IsDomain S] (σ : R →+* S) {h : ℕ}
    (b : Fin h → Fin h → R) (hb : σ (Matrix.of fun a l => b l a).det ≠ 0) (a : Fin h → S)
    (ha : ∑ l, a l • piMap σ (Fin h) (b l) = 0) : a = 0 := by sorry
