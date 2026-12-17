-- Prove2me | Theorems.hex_f7.hex_fa.Thm_GlobalTheory_ShFam_MuExp_mul_pow_le_rpow
-- name    : GlobalTheory.ShFam.MuExp.mul_pow_le_rpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:23:11.619867+00:00
-- url     : https://prove2.me/theorems/f7fa9510-3a69-58f3-aff5-07884dfedc82
-- title:
--   Mu Exp: mul pow le rpow
-- statement:
--   The Mu Exp construction uses the mul pow le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulPowLeRpow.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulPowLeRpow.lean#L99-L109

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodgeStatement
import Definitions.hex_d7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugatePointGramStatement
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MuExp
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
variable (x : ToroidalCompactificationData s)

theorem GlobalTheory.ShFam.MuExp.mul_pow_le_rpow {C r : ℝ} (k : ℕ) (hC : 1 ≤ C) (hr : Real.exp 1 ≤ r) :
    C * r ^ k ≤ r ^ ((k : ℝ) + Real.log C) := by sorry
