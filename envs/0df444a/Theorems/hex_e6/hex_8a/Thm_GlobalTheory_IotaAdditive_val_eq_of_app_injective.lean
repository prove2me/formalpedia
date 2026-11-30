-- Prove2me | Theorems.hex_e6.hex_8a.Thm_GlobalTheory_IotaAdditive_val_eq_of_app_injective
-- name    : GlobalTheory.IotaAdditive.val_eq_of_app_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:43:23.669798+00:00
-- url     : https://prove2.me/theorems/e68afb64-c781-40c8-b21f-1e00fc8f20e8
-- title:
--   Iota Additive: val eq of app injective
-- statement:
--   The Iota Additive construction uses the val eq of app injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IotaPointsAdditive.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IotaPointsAdditive.lean#L17-L35

import Mathlib
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IotaAdditive
open ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.IotaAdditive.val_eq_of_app_injective {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} (h : Y' ⟶ Y)
    (hinj : ∀ U, Function.Injective (h.app U).hom) (t : LB.Gen (LB.LinComb L φ ε))
    (t' : LB.Gen (LB.LinComb L φ' ε')) (hF : FormEq φ ε φ' ε') (ht : t.IsGen) (ht' : t'.IsGen)
    (H : ∀ y J, Good L y J → val t h y J = val t' h y J) {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (J)
    (hJ : Good L z J) : val t r z J = val t' r z J := by sorry
