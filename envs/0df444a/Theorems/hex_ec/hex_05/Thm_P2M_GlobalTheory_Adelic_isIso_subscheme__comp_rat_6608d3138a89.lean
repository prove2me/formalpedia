-- Prove2me | Theorems.hex_ec.hex_05.Thm_P2M_GlobalTheory_Adelic_isIso_subscheme__comp_rat_6608d3138a89
-- name    : P2M_GlobalTheory_Adelic_isIso_subscheme__comp_rat_6608d3138a89
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:35.292436+00:00
-- url     : https://prove2.me/theorems/ec05c529-c7df-54ae-9773-55c4a23cb923
-- title:
--   P2 M Global Theory Adelic is Iso subscheme  comp rat 6608d3138a89: P2 M Global Theory Adelic is Iso subscheme  comp rat 6608d3138a89
-- statement:
--   The P2 M Global Theory Adelic is Iso subscheme  comp rat 6608d3138a89 construction uses the P2 M Global Theory Adelic is Iso subscheme  comp rat 6608d3138a89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L22-L36

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace

theorem P2M_GlobalTheory_Adelic_isIso_subscheme__comp_rat_6608d3138a89 {Y : Scheme.{0}} (f : Y ⟶ Sp ℚ) (I : Y.IdealSheafData) (W : Y.affineOpens)
    (hW : ∀ y ∈ I.support, y ∈ W.1) (g : Γ(Y, W.1) →+* ℚ) (hg : RingHom.ker g = I.ideal W) :
    IsIso (I.subschemeι ≫ f) := by sorry

alias «GlobalTheory».«Adelic».«isIso_subschemeι_comp_rat» := P2M_GlobalTheory_Adelic_isIso_subscheme__comp_rat_6608d3138a89
