-- Prove2me | Theorems.hex_dc.hex_eb.Thm_P2M_LateralTheory_E_LeafProjModelPfImm_isIso___of_eq_top_51e329368013
-- name    : P2M_LateralTheory_E_LeafProjModelPfImm_isIso___of_eq_top_51e329368013
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:33.54587+00:00
-- url     : https://prove2.me/theorems/dcebc123-8731-5997-a631-093d7a3bc8bf
-- title:
--   P2 M Lateral Theory E Leaf Proj Model Pf Imm is Iso   of eq top 51e329368013: P2 M Lateral Theory E Leaf Proj Model Pf Imm is Iso   of eq top 51e329368013
-- statement:
--   The P2 M Lateral Theory E Leaf Proj Model Pf Imm is Iso   of eq top 51e329368013 construction uses the P2 M Lateral Theory E Leaf Proj Model Pf Imm is Iso   of eq top 51e329368013 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L39-L41

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm

theorem P2M_LateralTheory_E_LeafProjModelPfImm_isIso___of_eq_top_51e329368013 {X : Scheme.{0}} (W : X.Opens) (hW : W = ⊤) : IsIso W.ι := by sorry

alias «LateralTheory».«E».«LeafProjModelPfImm».«isIso_ι_of_eq_top» := P2M_LateralTheory_E_LeafProjModelPfImm_isIso___of_eq_top_51e329368013
