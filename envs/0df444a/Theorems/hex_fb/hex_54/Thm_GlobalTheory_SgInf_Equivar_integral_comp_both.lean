-- Prove2me | Theorems.hex_fb.hex_54.Thm_GlobalTheory_SgInf_Equivar_integral_comp_both
-- name    : GlobalTheory.SgInf.Equivar.integral_comp_both
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:07.820709+00:00
-- url     : https://prove2.me/theorems/fb546314-b76e-4213-b2e7-e0877ef747e2
-- title:
--   Equivar: integral comp both
-- statement:
--   The Equivar construction uses the integral comp both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IintEquivariant.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IintEquivariant.lean#L25-L38

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IintEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Equivar

theorem GlobalTheory.SgInf.Equivar.integral_comp_both {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A A' : E →L[ℂ] E) (B B' : F →L[ℂ] F) (h1 : A.comp A' = 1) (h2 : A'.comp A = 1)
    (h3 : B.comp B' = 1) (h4 : B'.comp B = 1) (φ : X → (F →L[ℂ] E)) :
    ∫ x, A.comp ((φ x).comp B) ∂μ = A.comp ((∫ x, φ x ∂μ).comp B) := by sorry
