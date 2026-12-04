-- Prove2me | Theorems.hex_e4.hex_55.Thm_GlobalTheory_ZH_CrdMove_crd_comb
-- name    : GlobalTheory.ZH.CrdMove.crd_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:00.379195+00:00
-- url     : https://prove2.me/theorems/e455a569-a98a-5165-90aa-26ce56d07e45
-- title:
--   Crd Move: crd comb
-- statement:
--   The Crd Move construction uses the crd comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L218-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L218-L255

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}

theorem GlobalTheory.ZH.CrdMove.crd_comb {V K : Type} [CommRing V] [CommRing K] {L : LB X} {T : Type} [Fintype T] {φ : T → (X' ⟶ X)}
    {φ' : T → (Y ⟶ X)} {ε : T → ℤ} {π : X' ⟶ Sp V} {π' : Y ⟶ Sp K} {f : V →+* K} {p : Y ⟶ X'}
    (hp : p ≫ π = π' ≫ spMap f) (hφ : ∀ k, φ' k = p ≫ φ k) {J : Type} [Fintype J]
    (σ : J → SecOver π (LB.LinComb L φ ε)) (s : I → SecOver π' (LB.LinComb L φ' ε)) (a : I → J → K)
    (hs : ∀ i, s i = ∑ j, a i j • pullOver L ε hp hφ (σ j)) (x : Sp R ⟶ Y) (ψ : K →+* R) (hx : x ≫ π' = spMap ψ)
    {w : J → R} (h : Crd (LB.LinComb L φ ε) σ (x ≫ p) w) :
    Crd (LB.LinComb L φ' ε) s x (fun i => ∑ j, ψ (a i j) * w j) := by sorry
