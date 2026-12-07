-- Prove2me | Theorems.hex_f5.hex_4b.Thm_GlobalTheory_CuspBound_inV_of_mem_B
-- name    : GlobalTheory.CuspBound.inV_of_mem_B
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:25.968857+00:00
-- url     : https://prove2.me/theorems/f54b4f2d-0c83-5ce0-81e7-120c3d6fb0b8
-- title:
--   Cusp Bound: in V of mem B
-- statement:
--   The Cusp Bound construction uses the in V of mem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalSectionBoundedNonzeroMultiple.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalSectionBoundedNonzeroMultiple.lean#L100-L112

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpace
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_23.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPoleStatement
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultiple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CuspBound.inV_of_mem_B {O : Type} [CommRing O] {β : O →+* c.F} (P : GlobalTheory.Reg.PChart Xo c β) {e : P.Ω} {T : CDVR}
    {io : c.F →+* T.Fr} (ψ : P.R e →+* T.Fr) (hψ : ∀ k, ψ (algebraMap c.F _ k) = io k) (hO : ∀ a, InV T (io (β a)))
    (hg : ∀ g : P.R e, (g : P.Ω) ∈ P.gens → InV T (ψ g)) (s : P.R e) (hs : (s : P.Ω) ∈ P.B) : InV T (ψ s) := by sorry
