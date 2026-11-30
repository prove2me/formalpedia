-- Prove2me | Theorems.hex_fb.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_CombMul_isComb_pt_iff
-- name    : GlobalTheory.CompanionTheory.Ar.CombMul.isComb_pt_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:44.000912+00:00
-- url     : https://prove2.me/theorems/fb6cda33-fa67-4a96-a148-5378f09306c0
-- title:
--   Comb Mul: is Comb pt iff
-- statement:
--   The Comb Mul construction uses the is Comb pt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsCombMatrixMul.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsCombMatrixMul.lean#L20-L29

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_85.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CombMul

theorem GlobalTheory.CompanionTheory.Ar.CombMul.isComb_pt_iff {S : Scheme.{0}} {G : Over S} [GrpObj G] {F : Type} [Field F] {x : Sp F ⟶ S} {V : Type}
    [AddCommGroup V] [Module F V] (M : LieModel G x V) {n : ℕ} (c : Fin n → F) (e : Fin n → V)
    (w : epsAt x ⟶ G) : IsComb c (fun i => M.pt (e i)) w ↔ w = M.pt (∑ i, c i • e i) := by sorry
