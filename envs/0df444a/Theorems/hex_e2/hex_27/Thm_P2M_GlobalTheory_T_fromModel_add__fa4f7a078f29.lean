-- Prove2me | Theorems.hex_e2.hex_27.Thm_P2M_GlobalTheory_T_fromModel_add__fa4f7a078f29
-- name    : P2M_GlobalTheory_T_fromModel_add__fa4f7a078f29
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:35.208569+00:00
-- url     : https://prove2.me/theorems/e227402d-4976-5eef-b59f-614224e3a92b
-- title:
--   P2 M Global Theory T from Model add  fa4f7a078f29: P2 M Global Theory T from Model add  fa4f7a078f29
-- statement:
--   The P2 M Global Theory T from Model add  fa4f7a078f29 construction uses the P2 M Global Theory T from Model add  fa4f7a078f29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelAddStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelAddStatement.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_fromModel_add__fa4f7a078f29 : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ Δ' : Y.Dv) (t t' : Y.X → Y.Fnˣ) (φ φ' : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → (∀ y, Δ'.IsEqn y (t' y)) → FromModel Y Δ t φ → FromModel Y Δ' t' φ' → FromModel Y (Δ + Δ') (fun y => t y * t' y) (fun v e y => φ v e y + φ' v e y) := by sorry

alias «GlobalTheory».«T».«fromModel_add'» := P2M_GlobalTheory_T_fromModel_add__fa4f7a078f29
