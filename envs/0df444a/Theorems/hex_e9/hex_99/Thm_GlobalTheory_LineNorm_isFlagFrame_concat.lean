-- Prove2me | Theorems.hex_e9.hex_99.Thm_GlobalTheory_LineNorm_isFlagFrame_concat
-- name    : GlobalTheory.LineNorm.isFlagFrame_concat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:54:29.453555+00:00
-- url     : https://prove2.me/theorems/e999fbeb-19fb-56f2-bea6-766601227509
-- title:
--   Line Norm: is Flag Frame concat
-- statement:
--   The Line Norm construction uses the is Flag Frame concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelPresentingDivisor.lean#L243-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelPresentingDivisor.lean#L243-L256

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAddStatement
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNegStatement
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstantStatement
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMaxStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_ba.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModelStatement
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.LineNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (C : FlagCpt Z e)
omit [NumberField F]

theorem GlobalTheory.LineNorm.isFlagFrame_concat :
    IsFlagFrame Z.t (C.π ≫ genι Z)
      (fun i : Fin (letters Dw).length => C.f0.v ((letters Dw).get i).1 ((letters Dw).get i).2)
      (fun y i => (fr C y).v ((letters Dw).get i).1 ((letters Dw).get i).2)
      (fun y i => dg C y ((letters Dw).get i).1 ((letters Dw).get i).2) := by sorry
