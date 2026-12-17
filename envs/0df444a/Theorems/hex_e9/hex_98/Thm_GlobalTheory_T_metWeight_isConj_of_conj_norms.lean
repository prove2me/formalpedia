-- Prove2me | Theorems.hex_e9.hex_98.Thm_GlobalTheory_T_metWeight_isConj_of_conj_norms
-- name    : GlobalTheory.T.metWeight_isConj_of_conj_norms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:01.485493+00:00
-- url     : https://prove2.me/theorems/e998103b-0a35-5667-93a3-2ab9d040bb6e
-- title:
--   T: met Weight is Conj of conj norms
-- statement:
--   The T construction uses the met Weight is Conj of conj norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsConjOfConjNormsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsConjOfConjNormsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNorms
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_04.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsConjOfConjNormsStatement
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_Adopt_metWeight_isConj_of_conj_norms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.metWeight_isConj_of_conj_norms : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (Δ : Y.Dv) (m : ∀ σ, C.Met Y σ Δ) (hm : ∀ σ y, PosAt (m σ) y), (∀ (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' Δ (m σ') (C.cx Y σ' (genAt Δ (under y'))) y' = C.pn Y σ Δ (m σ) (C.cx Y σ (genAt Δ (under y))) y) → ∀ σ σ', (metWeight Δ (m σ) (hm σ)).IsConj (metWeight Δ (m σ') (hm σ')) := by sorry
