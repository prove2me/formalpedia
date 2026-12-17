-- Prove2me | Theorems.hex_ee.hex_dd.Thm_GlobalTheory_DualEigFrame_form_dualGram_cols
-- name    : GlobalTheory.DualEigFrame.form_dualGram_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:19:29.286717+00:00
-- url     : https://prove2.me/theorems/eedd4a82-0fb7-5ca1-bfed-3301b1ffc62d
-- title:
--   Dual Eig Frame: form dual Gram cols
-- statement:
--   The Dual Eig Frame construction uses the form dual Gram cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L53-L60

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_49.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEigenHodgeMetric
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualEigFrame
open Matrix

theorem GlobalTheory.DualEigFrame.form_dualGram_cols {g : ℕ} {κ : Type} [Fintype κ] (P : Matrix (Fin g) κ ℂ) (Gm : Matrix (Fin g) (Fin g) ℂ)
    (s s' : κ) :
    HermFrame.form (HermFrame.dualGram Gm) (fun b => P b s) (fun b => P b s') = (Pᴴ * Gm⁻¹ * P) s' s := by sorry
