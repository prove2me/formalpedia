-- Prove2me | Theorems.hex_e0.hex_0d.Thm_GalTw_GlobalTheory_RoadU_Window_norm_eq_one_of_isUnitarisable
-- name    : GalTw.GlobalTheory.RoadU.Window.norm_eq_one_of_isUnitarisable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:49:01.006038+00:00
-- url     : https://prove2.me/theorems/e00d23e3-5646-5dff-a8fe-698526e52a20
-- title:
--   Window: norm eq one of is Unitarisable
-- statement:
--   The Window construction uses the norm eq one of is Unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/NormEqOneOfIsUnitarisable.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/NormEqOneOfIsUnitarisable.lean#L38-L45

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupercuspidalSupportTwistNuCharactersStatement
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Holds7SizeAway
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralOfIsSubquotientProdIrr
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Definitions.hex_d9.hex_06.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_NormEqOneOfIsUnitarisable
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_33.hex_4a.Thm_GlobalTheory_LocGL_UnitaryOrder_norm_eq_one_of_isUnitarisable
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RoadU
open GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GalTw.GlobalTheory GalTw.GlobalTheory.RoadU GalTw.GlobalTheory.RoadU.Window
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GalTw.GlobalTheory.RoadU.Window.norm_eq_one_of_isUnitarisable {μ : kˣ →* ℂˣ} (hμ : IsSmoothChar μ)
    (hu : IsUnitarisable (IrrGL.ofChar μ hμ).rep) (z : kˣ) : ‖((μ z : ℂˣ) : ℂ)‖ = 1 := by sorry
