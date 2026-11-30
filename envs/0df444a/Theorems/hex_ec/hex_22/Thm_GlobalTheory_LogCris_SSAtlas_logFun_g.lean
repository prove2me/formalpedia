-- Prove2me | Theorems.hex_ec.hex_22.Thm_GlobalTheory_LogCris_SSAtlas_logFun_g
-- name    : GlobalTheory.LogCris.SSAtlas.logFun_g
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:57:01.314159+00:00
-- url     : https://prove2.me/theorems/ec225193-b158-5d62-b83d-4b1634c5221d
-- title:
--   SSAtlas: log Fun g
-- statement:
--   The SSAtlas construction uses the log Fun g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistable.lean#L219-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistable.lean#L219-L227

import Mathlib
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSSFun
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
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
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.LogCris
variable {O : Type} [CommRing O]
open GlobalTheory.LogCris.SSAtlas
variable {ϖ : O} {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {ι A : Type} [Fintype ι]
  {k : Type} [CommRing k] (κ : O →+* k)

theorem GlobalTheory.LogCris.SSAtlas.logFun_g (C : SSAtlas ϖ X q ι A) (α β : A) (i : ι) {B : CommRingCat.{0}} (y : PtOver X q κ B)
    (h : ⊤ ≤ y.1.2 ⁻¹ᵁ (C.U α ⊓ C.U β)) :
    ((C.logFun κ).g α β i (B := B) y : B) = GlobalTheory.Cris.evalAt y.1.2 (C.U α ⊓ C.U β) h (C.G α β i) := by sorry
