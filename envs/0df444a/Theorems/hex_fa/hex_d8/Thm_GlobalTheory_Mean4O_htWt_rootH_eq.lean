-- Prove2me | Theorems.hex_fa.hex_d8.Thm_GlobalTheory_Mean4O_htWt_rootH_eq
-- name    : GlobalTheory.Mean4O.htWt_rootH_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:44:29.718339+00:00
-- url     : https://prove2.me/theorems/fad88fe0-20f8-5d32-8efe-25878dbe2a94
-- title:
--   Mean4 O: ht Wt root H eq
-- statement:
--   The Mean4 O construction uses the ht Wt root H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L100-L116

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.htWt_rootH_eq : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (u : D.what₂.Tau → Fin O.N → ℝ) (x : (O.var c).X), IsClosed ({x} : Set (O.var c).X) → O.htWt (O.rootH c) u x = O.htWt (O.root0 c ∅) u x + (∑ σ : D.what₂.LL →+* ℂ, ∑ᶠ (w : Pts (O.var c) σ) (_ : under w = x), O.chg c none u σ w) / ((Module.finrank ℚ D.what₂.LL : ℝ) * (Nat.card {y : AlgPt (O.var c) // below y.1 = x} : ℝ)) := by sorry
