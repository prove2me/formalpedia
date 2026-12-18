-- Prove2me | Theorems.hex_f4.hex_16.Thm_GlobalTheory_CovHt_Link_drAt_nonneg
-- name    : GlobalTheory.CovHt.Link.drAt_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:43.171759+00:00
-- url     : https://prove2.me/theorems/f4169639-ab13-5947-a262-6089ec10f978
-- title:
--   Link: dr At nonneg
-- statement:
--   The Link construction uses the dr At nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DrAtNonneg.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DrAtNonneg.lean#L25-L27

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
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
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Toroidal Formalism.L2.Geo
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)

theorem GlobalTheory.CovHt.Link.drAt_nonneg (la : AllWt.Weight S.Dw) {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] (p : ℕ)
    (x : Sp C ⟶ (Φ.C k).Y.X) (f : (Φ.C k).Y.Fn) : 0 ≤ drAt Φ k la p x f := by sorry
