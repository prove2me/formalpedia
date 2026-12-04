-- Prove2me | Theorems.hex_f1.hex_a2.Thm_GlobalTheory_UPel_exists_obj_ofHost
-- name    : GlobalTheory.UPel.exists_obj_ofHost
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:55.96325+00:00
-- url     : https://prove2.me/theorems/f1a2ceac-8a89-5f45-ac67-4a4a669bbd48
-- title:
--   UPel: exists obj of Host
-- statement:
--   The UPel construction uses the exists obj of Host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDefiniteDatumGoodObj.lean#L324-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDefiniteDatumGoodObj.lean#L324-L329

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
attribute [instance] _root_.GlobalTheory.UPel.Datum.acg _root_.GlobalTheory.UPel.Datum.mod
variable {F}
variable {S : Scheme.{0}}
attribute [instance] Obj.grp Obj.comm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.UPel.exists_obj_ofHost (D : Geo.Tor.Datum H) (hD : 1 ≤ D.p + D.q) (p N : ℕ) (hN : 0 < N) :
    ∃ o : Obj (Datum.ofHost D) p N (𝟙 (Sp ℂ) ≫ spMap ((Datum.ofHost D).OEp p).subtype),
      SmoothOfRelativeDimension (Module.finrank ℚ E / 2 * (Datum.ofHost D).n) o.A.hom ∧
        ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ o.A, x ≠ 1 := by sorry
